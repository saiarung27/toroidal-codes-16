"""Certificate node trees and chunk tokens for the Lean generator.

Ported from Toroidal/Checker/Bench/certread.py and mkchunks.py (Duet's
benchmark tooling, which follows evidence/verify.cpp), made strict:
every failure is a ValueError naming the root, the parsed span must
match the certificate span exactly, and first-fit colouring failure is
fatal rather than an assert.  Untrusted: anything wrong here makes a
Lean `checkChunk ... = true` decide fail, never a false theorem.

Order is load-bearing.  A node's vertices stay in the order inherited
from the certificate root (candidates in certificate order, children
the later neighbours of the branch word), and leaves are coloured
first-fit in that inherited order.  Colouring in index order fails
real leaves, so nothing here may sort vertices.
"""

TAG_BR, TAG_REF, TAG_NEW, TAG_PUT, TAG_END = 1, 2, 3, 4, 5


def tok(tag, payload):
    return 8 * payload + tag


class Node:
    __slots__ = ("V", "k", "branches", "leaf", "cutset", "_leaf_codes")

    def __init__(self, V, k):
        self.V, self.k = V, k
        self.branches = []   # (branch word index, child Node), certificate order
        self.leaf = None     # remaining vertices, inherited order
        self.cutset = set()  # id()s of children cut into their own chunks
        self._leaf_codes = None


def build_tree(data, root, row, context, k0=13):
    """Rebuild one root's node tree, following verify.cpp exactly.

    `data` is the u16 stream, `root` a certificates.Root (its span is
    the tree), `row(x)` the adjacency mask of x under the anchor.
    """
    pos = root.start

    def node(order, k):
        nonlocal pos
        if k < 1:
            raise ValueError(f"{context}: node at k={k}")
        n = Node(sum(1 << x for x in order), k)
        order = list(order)
        while True:
            if pos >= root.stop:
                raise ValueError(f"{context}: tree runs past its certificate span")
            t = data[pos]
            pos += 1
            if t == 0:
                break
            if t not in order:
                raise ValueError(f"{context}: branch on absent vertex {t}")
            order.remove(t)
            mask = row(t)
            child = [x for x in order if (mask >> x) & 1]
            n.branches.append((t, node(child, k - 1)))
        n.leaf = order
        return n

    tree = node(list(root.candidates), k0)
    if pos != root.stop:
        raise ValueError(f"{context}: tree ended at {pos}, span ends at {root.stop}")
    if tree.V != root.mask:
        raise ValueError(f"{context}: root mask does not match the certificate mask")
    return tree


def first_fit(order, row, limit):
    """First-fit colouring in the given order; classes, or None if over limit."""
    classes, cmask = [], []
    for x in order:
        mask = row(x)
        for i, m in enumerate(cmask):
            if mask & m == 0:
                classes[i].append(x)
                cmask[i] |= 1 << x
                break
        else:
            if len(classes) == limit:
                return None
            classes.append([x])
            cmask.append(1 << x)
    return classes


def leaf_tokens(n, row, context):
    if n._leaf_codes is None:
        classes = first_fit(n.leaf, row, n.k - 1)
        if classes is None:
            raise ValueError(
                f"{context}: first-fit needs more than {n.k - 1} classes "
                f"at a k={n.k} leaf of {len(n.leaf)} vertices")
        out = []
        for cl in classes:
            out.append(tok(TAG_NEW, cl[0]))
            out.extend(tok(TAG_PUT, x) for x in cl[1:])
        out.append(tok(TAG_END, 0))
        n._leaf_codes = out
    return n._leaf_codes


def walk(n):
    yield n
    for _, c in n.branches:
        yield from walk(c)


def walk_inline(n):
    yield n
    for _, ch in n.branches:
        if id(ch) not in n.cutset:
            yield from walk_inline(ch)


def cut(root, row, limit, context):
    """Mark children to become separate chunks so each chunk has about
    `limit` tokens.  Returns the chunk roots, the given root first;
    cut children are appended after their parents, so reversed index
    order is a valid order to prove chunks in.  A chunk whose own leaf
    and branches already exceed `limit` stays whole (there is nothing
    smaller to cut it into at this node)."""

    def cost(n):
        c = len(leaf_tokens(n, row, context)) + len(n.branches)
        kids = []
        for _, ch in n.branches:
            cc = cost(ch)
            kids.append((cc, ch))
            c += cc
        n.cutset = set()
        # Largest child first; sort is stable, so equal costs keep
        # certificate order and the output is deterministic.
        for cc, ch in sorted(kids, key=lambda t: -t[0]):
            if c <= limit:
                break
            n.cutset.add(id(ch))
            c -= cc - 1
        return c

    cost(root)
    chunks = [root]
    i = 0
    while i < len(chunks):
        for n in walk_inline(chunks[i]):
            for _, ch in n.branches:
                if id(ch) in n.cutset:
                    chunks.append(ch)
        i += 1
    return chunks


def chunk_tokens(n, row, context, refidx):
    """Preorder tokens for one chunk.  `refidx(child)` is called in
    preorder encounter order for each cut child and must return its
    position in the chunk's refs list; the caller records that order,
    it is never re-derived."""
    out = []
    for x, ch in n.branches:
        out.append(tok(TAG_BR, x))
        if id(ch) in n.cutset:
            out.append(tok(TAG_REF, refidx(ch)))
        else:
            out.extend(chunk_tokens(ch, row, context, refidx))
    out.extend(leaf_tokens(n, row, context))
    return out


def pack(codes, block=128):
    """Pack token codes into blocks, first token least significant."""
    blocks = []
    for i in range(0, len(codes), block):
        v = 0
        for c in reversed(codes[i:i + block]):
            v = v * 65536 + c
        blocks.append(v)
    return blocks
