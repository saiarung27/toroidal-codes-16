"""Deterministic front end for the existing L=4 little-endian certificates.

This is a data generator, not a proof checker. Lean must verify all emitted data.
"""
from array import array
from collections import defaultdict
from dataclasses import dataclass
from itertools import permutations, product
from pathlib import Path
import argparse
import sys


@dataclass(frozen=True)
class Root:
    point: int
    candidates: tuple
    mask: int
    start: int
    stop: int


def read_certificate(path, n):
    data = array("H")
    raw = path.read_bytes()
    if len(raw) % 2 or data.itemsize != 2:
        raise ValueError("expected complete u16 tokens")
    data.frombytes(raw)
    if sys.byteorder != "little":
        data.byteswap()
    at = nodes = 0
    roots = defaultdict(dict)

    def take():
        nonlocal at
        if at >= len(data):
            raise ValueError("truncated certificate")
        v = data[at]
        at += 1
        return v

    while at < len(data):
        b, z, size = take(), take(), take()
        if not (0 < b < n and 0 < z < n and size < n) or z in roots[b]:
            raise ValueError("invalid or duplicate root")
        candidates = tuple(take() for _ in range(size))
        if len(set(candidates)) != size or any(not 0 < v < n for v in candidates):
            raise ValueError("invalid or duplicate candidate")
        start = at
        depth = 1
        while depth:
            v = take()
            if v == 0:
                depth -= 1
                nodes += 1
            elif v < n and depth < 13:
                depth += 1
            else:
                raise ValueError("invalid branch label or depth")
        roots[b][z] = Root(z, candidates, sum(1 << v for v in candidates), start, at)
    return data, roots, nodes


def index(q, word):
    out = 0
    for d in word:
        out = out * q + d
    return out


def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Geometry:
    def __init__(self, q):
        self.q = q
        self.words = list(product(range(q), repeat=4))
        magnitudes = [tuple(sorted((min(x, q - x) for x in w), reverse=True))
                      for w in self.words]
        self.kinds = [(sum(x*x for x in w), -index(q, w)) for w in magnitudes]

    def anchor_indices(self, threshold):
        return sorted({-b for d, b in self.kinds if d >= threshold},
                      key=self.kinds.__getitem__)

    def adjacency(self, b):
        q = self.q
        allowed = [w for w, k in zip(self.words, self.kinds) if k >= self.kinds[b]]
        cache = {}

        def row(i):
            if i not in cache:
                a, b1, c, d = self.words[i]
                mask = bytearray((len(self.words) + 7) // 8)
                for x, y, z, w in allowed:
                    j = (((a+x) % q * q + (b1+y) % q) * q + (c+z) % q) * q + (d+w) % q
                    mask[j >> 3] |= 1 << (j & 7)
                cache[i] = int.from_bytes(mask, "little")
            return cache[i]
        return row

    def stabilizer(self, b):
        q = self.q
        anchor = self.words[b]
        return [(p, s) for p in permutations(range(4)) for s in product((1, -1), repeat=4)
                if tuple(s[j]*anchor[p[j]] % q for j in range(4)) == anchor]

    def orbit(self, b, z, group):
        q, anchor, w = self.q, self.words[b], self.words[z]
        images = set()
        for p, s in group:
            u = tuple(s[j]*w[p[j]] % q for j in range(4))
            images.add(index(q, u))
            images.add(index(q, ((a-x) % q for a, x in zip(anchor, u))))
        return sum(1 << x for x in images)

    def peel(self, b, roots, row):
        alive = row(0) & row(b)
        group = self.stabilizer(b)
        ordered = [roots[z] for z in sorted(roots)]
        if any(not (alive >> r.point & 1) for r in ordered):
            raise ValueError(f"root outside common neighborhood: {b}")
        while alive:
            before = alive
            for r in ordered:
                z = r.point
                if alive >> z & 1 and not (alive & row(z) & ~r.mask):
                    orbit = self.orbit(b, z, group)
                    if orbit & alive != orbit:
                        raise ValueError(f"incomplete orbit: {b}, {z}")
                    alive ^= orbit
                    yield r, orbit
            if alive == before:
                raise ValueError(f"stalled orbit elimination: {b}")


def summarize(q, threshold, path):
    g = Geometry(q)
    _, roots, nodes = read_certificate(path, len(g.words))
    anchors = g.anchor_indices(threshold)
    if not roots.keys() <= set(anchors):
        raise ValueError("extra anchor")
    removed = sum(orbit.bit_count() for b in anchors
                  for _, orbit in g.peel(b, roots.get(b, {}), g.adjacency(b)))
    return len(anchors), sum(map(len, roots.values())), nodes, removed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, choices=range(3, 9))
    parser.add_argument("threshold", type=int, choices=range(1, 65))
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    for name, value in zip(("anchors", "roots", "nodes", "third_points"),
                           summarize(args.q, args.threshold, args.certificate)):
        print(f"{name}={value}")
