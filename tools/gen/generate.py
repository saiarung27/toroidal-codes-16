"""Generate Lean for one q from its C++ certificate.  Not trusted.

Reads evidence/<q>-4-<t>.proof with the strict parser in
certificates.py, rebuilds node trees and the orbit-elimination order,
and emits, under Toroidal/Gen/ by default:

    Q<q>/Params.lean   rotation literals + paramsCheck (once per q)
    Q<q>/A<b>.lean     per anchor: checked base mask, lookup, chunks
                       with NodeOK facts, PeelData, excluded.  At q = 8 a
                       nonempty anchor is split (A<b>/Base.lean, chunk
                       groups C<i>, peel groups P<i>, assembly A<b>.lean)
                       at the measured caps in leanemit.emit_anchor_split
    Q<q>.lean          anchors equation + case split, Lean index order

Failure modes, handled before anything is written: counts (anchors,
roots, nodes, third points) must match evidence/second.log exactly;
the Lean anchor list is recomputed from the contract definitions in
index order and must agree as a set with the geometry front end (the
three orders in play -- Lean, kind, certificate -- already differ at
q = 6); every certificate root must be peeled exactly once (peel.cpp
does not guarantee it); a witness symmetry sending each orbit point
to z must exist in the recomputed stabilizer; first-fit colouring in
inherited order must succeed at every leaf; `listed` is the
certificate mask itself, the same literal the chunk proves NodeOK
for, never a recomputed neighbourhood.  Output is deterministic and
its sha256 is printed; generating twice must be byte-identical.

q = 3..6 and 8.  q = 7 is gated (Tuesday 12:00 go/no-go) and is not
generated here: it has no CONFIG entry, on purpose.

Layout at q = 8 is the Phase 3 measurement, not a guess
(Toroidal/Checker/Bench/logs/2026-12-14-optimization.md): direct
rotation against the hybrid packed-8 table on real chunks -- the
hybrid about 2.4x faster and half the memory inside chunks, at about
41 CPU s of table parse plus entry check per anchor -- so anchors at
or above HYBRID_PLACEMENTS get the table and the rest keep rotation;
chunk and peel files are capped where the measured peaks stay near
or under about 1.8 GB, except single peel roots no split can shrink.

usage: python3 tools/gen/generate.py Q [--limit N] [--root DIR]
         [--module Toroidal.Gen] [--anchors b,b] [--no-index]
"""
import argparse
import hashlib
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificates import Geometry, points, read_certificate
import leanemit
from leanemit import ChunkData, RootData
from trees import build_tree, chunk_tokens, cut, walk, walk_inline

# q -> (upper threshold t, certificate).  Lower bounds live in
# Toroidal/Witness.lean; Main.lean joins the two.
CONFIG = {3: (3, "3-4-3.proof"), 4: (5, "4-4-5.proof"),
          5: (7, "5-4-7.proof"), 6: (13, "6-4-13.proof"),
          8: (20, "8-4-20.proof")}

# Split-anchor layout and the hybrid-table threshold, q = 8 only.
# Break-even from the Phase 3 numbers: about 41 CPU s of table parse
# plus rotateEntriesCheck against 0.44-0.70 CPU ms saved per colour
# placement, so roughly 60,000-95,000 placements; 100,000 keeps the
# table only where it clearly pays (q = 8: anchors 1737, 2176, 2184;
# the next anchor has 31,482 placements).
SPLIT_Q = {8}
HYBRID_PLACEMENTS = 100000


def lean_anchors(g, t):
    """Contract.anchors recomputed: canonical words at squared distance
    at least t from zero, in increasing index order (allWords order)."""
    q, out = g.q, []
    for i, w in enumerate(g.words):
        mags = sorted((min(d, q - d) for d in w), reverse=True)
        if mags == list(w) and sum(m * m for m in mags) >= t:
            out.append(i)
    return out


def expected_counts(repo, q, t):
    for line in (repo / "evidence/second.log").read_text().splitlines():
        m = re.fullmatch(rf"PASS {q} 4 {t} edge_types=(\d+) third_points=(\d+) "
                         rf"roots=(\d+) nodes=(\d+)", line.strip())
        if m:
            a, third, roots, nodes = map(int, m.groups())
            return dict(anchors=a, third_points=third, roots=roots, nodes=nodes)
    raise ValueError(f"no PASS line for q={q} t={t} in evidence/second.log")


def group(g, b):
    """The anchor group in Lean's shape: (src, neg, reflected) for each
    signed permutation fixing b, unreflected then reflected.  Data
    equality matters (even q has distinct data acting identically),
    so nothing is simplified."""
    return [(p, tuple(s == -1 for s in signs), reflected)
            for p, signs in g.stabilizer(b) for reflected in (False, True)]


def apply_sym(q, bword, sym, x):
    src, neg, reflected = sym
    u = tuple((-x[src[j]] if neg[j] else x[src[j]]) % q for j in range(4))
    return tuple((a - d) % q for a, d in zip(bword, u)) if reflected else u


def witnesses(g, b, z, orbit_mask, grp, context):
    """(point, witness) pairs, point index ascending; the first group
    element sending the point to z (note the direction)."""
    out = []
    for x in points(orbit_mask):
        for sym in grp:
            if apply_sym(g.q, g.words[b], sym, g.words[x]) == g.words[z]:
                out.append((g.words[x], sym))
                break
        else:
            raise ValueError(f"{context}: no stabilizer witness sends {x} to {z}")
    return out


def prepare_root(data, root, row, limit, context, z):
    tree = build_tree(data, root, row, context)
    chunks = cut(tree, row, limit, context)
    names = {id(c): f"r{z}c{j}" for j, c in enumerate(chunks)}
    out = []
    for c in chunks:
        refs = []

        def refidx(child, refs=refs):
            refs.append(child)
            return len(refs) - 1

        codes = chunk_tokens(c, row, context, refidx)
        inline = list(walk_inline(c))
        out.append(ChunkData(
            name=names[id(c)], V=c.V, k=c.k, codes=codes,
            refs=[(ch.V, ch.k, names[id(ch)]) for ch in refs],
            placements=sum(len(n.leaf) for n in inline), nodes=len(inline)))
    stats = dict(nodes=sum(1 for _ in walk(tree)),
                 placements=sum(len(n.leaf) for n in walk(tree)),
                 branches=sum(len(n.branches) for n in walk(tree)),
                 chunks=len(chunks), refs=sum(len(c.refs) for c in out),
                 tokens=sum(len(c.codes) for c in out),
                 max_tokens=max(len(c.codes) for c in out))
    return out, stats


def generate(q, limit, repo, only=None):
    t, cert = CONFIG[q]
    g = Geometry(q)
    data, cert_roots, cert_nodes = read_certificate(repo / "evidence" / cert,
                                                    len(g.words))
    anchors = lean_anchors(g, t)
    if set(anchors) != set(g.anchor_indices(t)):
        raise ValueError(f"q={q}: Lean anchors and geometry anchors disagree")
    if not cert_roots.keys() <= set(anchors):
        raise ValueError(f"q={q}: certificate has an anchor Lean does not")
    per_anchor, total = {}, dict(anchors=len(anchors), roots=0, nodes=0,
                                 third_points=0, placements=0, branches=0,
                                 chunks=0, refs=0, tokens=0, max_tokens=0)
    for b in anchors:
        row = g.adjacency(b)
        grp = group(g, b)
        peeled = list(g.peel(b, cert_roots.get(b, {}), row))
        if sorted(r.point for r, _ in peeled) != sorted(cert_roots.get(b, {})):
            raise ValueError(f"q={q} b={b}: peeled roots are not exactly "
                             f"the certificate roots, each once")
        roots, stats = [], dict(nodes=0, placements=0, branches=0, chunks=0,
                                refs=0, tokens=0, max_tokens=0, third_points=0)
        alive = row(0) & row(b)
        for root, orbit_mask in peeled:
            ctx = f"q={q} b={b} z={root.point}"
            chunks, s = prepare_root(data, root, row, limit, ctx, root.point)
            before, alive = alive, alive ^ orbit_mask
            roots.append(RootData(
                z=root.point, zword=g.words[root.point], listed=root.mask,
                orbit=witnesses(g, b, root.point, orbit_mask, grp, ctx),
                alive_before=before, alive_after=alive, chunks=chunks))
            stats["third_points"] += orbit_mask.bit_count()
            for key in s:
                stats[key] = max(stats[key], s[key]) if key == "max_tokens" \
                    else stats[key] + s[key]
        if alive:
            raise ValueError(f"q={q} b={b}: peel ends with {alive.bit_count()} alive")
        per_anchor[b] = dict(
            base=row(0), roots=roots, stats=stats, group=grp,
            alive=(row(0) & row(b)).bit_count(),
            table_masks=([row(i) for i in range(q ** 4)]
                         if q in SPLIT_Q
                         and stats["placements"] >= HYBRID_PLACEMENTS else None))
        total["roots"] += len(roots)
        for key in ("nodes", "third_points", "placements", "branches",
                    "chunks", "refs", "tokens"):
            total[key] += stats[key]
        total["max_tokens"] = max(total["max_tokens"], stats["max_tokens"])
    if total["nodes"] != cert_nodes:
        raise ValueError(f"q={q}: rebuilt {total['nodes']} nodes, "
                         f"certificate stream has {cert_nodes}")
    want = expected_counts(repo, q, t)
    got = {k: total[k] for k in want}
    if got != want:
        raise ValueError(f"q={q}: counts {got} do not match second.log {want}")
    if only is not None:
        unknown = set(only) - set(anchors)
        if unknown:
            raise ValueError(f"q={q}: not anchors: {sorted(unknown)}")
    return t, cert, g, anchors, per_anchor, total


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("q", type=int, choices=sorted(CONFIG))
    ap.add_argument("--limit", type=int, default=20000, help="chunk token limit")
    ap.add_argument("--root", type=Path, help="output root (default: the repo)")
    ap.add_argument("--module", default="Toroidal.Gen")
    ap.add_argument("--anchors", help="comma-separated anchor indices to emit")
    ap.add_argument("--no-index", action="store_true")
    a = ap.parse_args()
    repo = Path(__file__).resolve().parents[2]
    only = [int(x) for x in a.anchors.split(",")] if a.anchors else None
    t, cert, g, anchors, per_anchor, total = generate(a.q, a.limit, repo, only)
    emit = anchors if only is None else [b for b in anchors if b in set(only)]
    source = f"evidence/{cert}"
    gen = (a.root or repo) / Path(*a.module.split("."))
    files = {gen / f"Q{a.q}" / "Params.lean":
             leanemit.emit_params(a.q, a.module, source)}
    for b in emit:
        d, s = per_anchor[b], per_anchor[b]["stats"]
        counts = (f"{len(d['roots'])} root(s), {s['nodes']} node(s), "
                  f"{s['placements']} colour placements, {s['chunks']} chunk(s), "
                  f"{s['refs']} ref(s), {s['third_points']} third points")
        if a.q in SPLIT_Q and d["roots"]:
            parts, assembly = leanemit.emit_anchor_split(
                a.q, a.module, b, g.words[b], d["base"], d["roots"],
                d["group"], source, counts, d["table_masks"])
            for name, text in parts.items():
                files[gen / f"Q{a.q}" / f"A{b}" / name] = text
            files[gen / f"Q{a.q}" / f"A{b}.lean"] = assembly
        else:
            files[gen / f"Q{a.q}" / f"A{b}.lean"] = leanemit.emit_anchor(
                a.q, a.module, b, g.words[b], d["base"], d["roots"], d["group"], source, counts)
    if not a.no_index:
        if only is not None:
            raise ValueError("an index needs every anchor; use --no-index")
        files[gen / f"Q{a.q}.lean"] = leanemit.emit_index(
            a.q, t, a.module, [(b, g.words[b]) for b in anchors], source)
    digest = hashlib.sha256()
    for path in sorted(files):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(files[path])
        digest.update(str(path.relative_to(gen)).encode() + b"\0"
                      + files[path].encode() + b"\0")
    for b in emit:
        d, s = per_anchor[b], per_anchor[b]["stats"]
        print(f"anchor {b} {g.words[b]} roots={len(d['roots'])} nodes={s['nodes']} "
              f"placements={s['placements']} chunks={s['chunks']} refs={s['refs']} "
              f"third={s['third_points']} alive0={d['alive']} G={len(d['group'])}")
    print(f"q={a.q} t={t} limit={a.limit} " +
          " ".join(f"{k}={v}" for k, v in total.items()) +
          f" files={len(files)} bytes={sum(len(v) for v in files.values())} "
          f"sha256={digest.hexdigest()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
