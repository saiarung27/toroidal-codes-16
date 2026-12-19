"""Reader for evidence/*.proof (format: evidence/README.md, checker evidence/verify.cpp).

Benchmark and example tooling for Duet. Not trusted: anything it gets wrong makes a
chunk fail to check. Python 3 standard library only.
"""
import struct
from functools import lru_cache


class Space:
    """Words of Z_q^L numbered base q, first coordinate most significant (Contract.idx)."""

    def __init__(self, q, L=4):
        self.q, self.L = q, L
        self.N = q ** L
        self.words = []
        for n in range(self.N):
            w = []
            for _ in range(L):
                w.append(n % q)
                n //= q
            self.words.append(tuple(reversed(w)))

    def number(self, w):
        v = 0
        for d in w:
            v = v * self.q + d
        return v

    def etype(self, a, b):
        """(squared distance, number of the decreasing magnitude list), as Contract.etype."""
        q = self.q
        mags = []
        s = 0
        for x, y in zip(self.words[a], self.words[b]):
            d = abs(x - y)
            t = min(d, q - d)
            s += t * t
            mags.append(t)
        return (s, self.number(sorted(mags, reverse=True)))

    @staticmethod
    def at_least(h, s):
        """Contract.atLeast h s."""
        return h[0] < s[0] or (h[0] == s[0] and s[1] <= h[1])

    def digit_select(self, j, lo, hi):
        """Mask of all idx positions whose digit j lies in [lo, hi)."""
        q, L = self.q, self.L
        s = q ** (L - 1 - j)
        block = ((1 << ((hi - lo) * s)) - 1) << (lo * s)
        m = 0
        for h in range(q ** j):
            m |= block << (h * q * s)
        return m

    def translate(self, m, x):
        """Mask of {y + x : y in m}: rotate each base-q digit block by x's digit."""
        q, L = self.q, self.L
        for j, c in enumerate(self.words[x]):
            if c == 0:
                continue
            s = q ** (L - 1 - j)
            low = self.digit_select(j, 0, q - c)
            m = ((m & low) << (c * s)) | ((m & ~low) >> ((q - c) * s))
        return m

    def adj_masks(self, b):
        """adjMask b x for every x, as Python ints over idx bits."""
        h = self.etype(0, b)
        base = 0
        for y in range(self.N):
            if self.at_least(h, self.etype(0, y)):
                base |= 1 << y
        full = (1 << self.N) - 1
        return [self.translate(base, x) & full for x in range(self.N)]


class Node:
    __slots__ = ("branches", "V", "k", "leaf", "cutset")

    def __init__(self, V, k):
        self.V, self.k = V, k
        self.branches = []  # list of (x, child Node)
        self.leaf = None    # remaining vertices in inherited (root) order


class Root:
    __slots__ = ("b", "z", "ids", "node")


def read_proof(path, space, k0=13):
    """Parse a proof file into roots with explicit node trees (V as idx masks)."""
    data = open(path, "rb").read()
    vals = struct.unpack("<%dH" % (len(data) // 2), data)
    pos = 0

    def get():
        nonlocal pos
        v = vals[pos]
        pos += 1
        return v

    roots = []
    while pos < len(vals):
        r = Root()
        r.b, r.z, m = get(), get(), get()
        r.ids = [get() for _ in range(m)]
        roots.append((r, pos))

        # skip the node tree; build_tree parses it later with adjacency
        def skip():
            while get() != 0:
                skip()
        skip()
    return vals, roots


def build_tree(vals, start, ids, masks, k0=13):
    """Rebuild the node tree of one root, following verify.cpp exactly."""
    pos = start

    def get():
        nonlocal pos
        v = vals[pos]
        pos += 1
        return v

    def node(order, k):
        """order: active vertices in inherited order."""
        V = 0
        for x in order:
            V |= 1 << x
        n = Node(V, k)
        order = list(order)
        t = get()
        while t != 0:
            assert t in order, "branch on absent vertex"
            order.remove(t)
            child = [x for x in order if (masks[t] >> x) & 1]
            n.branches.append((t, node(child, k - 1)))
            t = get()
        n.leaf = order
        return n

    return node(list(ids), k0)


def first_fit(order, masks, limit):
    """First-fit colouring in the given order; returns classes or None if > limit."""
    classes, cmask = [], []
    for x in order:
        for i, m in enumerate(cmask):
            if masks[x] & m == 0:
                classes[i].append(x)
                cmask[i] |= 1 << x
                break
        else:
            if len(classes) == limit:
                return None
            classes.append([x])
            cmask.append(1 << x)
    return classes


def walk(n):
    yield n
    for _, c in n.branches:
        yield from walk(c)
