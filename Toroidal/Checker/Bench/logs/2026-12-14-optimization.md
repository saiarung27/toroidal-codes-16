# Optimization gate, 14 Dec 2026 (Muse proof lane)

Shared VM, contended (load 2-4, 1.5 shared CPUs), one Lean 4.19.0 process at a
time, hard timeouts after the flat-table incident below. CPU seconds are the
comparison metric; wall is noisier. Kernel seconds are Lean profiler
"type checking took" with `-Dprofiler=true -Dprofiler.threshold=1`.
Sample, exactly: `evidence/8-4-20.proof` root 0 (anchor 4200, idx 2176, 950
candidates, Duet's cut at 20,000 tokens, 240 chunks), chunks C0 (19,901 tokens,
19,252 placements, 86 nodes, 239 refs), C10 (2,960 / 2,887 / 37 / 0) and
C24 (2,754 / 2,695 / 30 / 0). Not all 240 chunks: RAM and time on this VM.
All representations ran the same find-parameterized loops; every chunk passed.

## Failure modes considered first

- Literal parsing is superlinear in literal size (measured below: it kills
  flat and large-block packing outright).
- A packed shift copies the block: block size trades tree levels against
  GMP copy width and parse cost.
- Kernel whnf cache may already share repeated `find x` terms, so micro
  lookup timings can overstate real-chunk wins; real chunks were measured.
- Any representation must keep `LookupCorrect` decidable by `tableCheck`,
  arbitrary invalid indices harmless, and soundness representation-free.
- Chunk startup (table import alone) measured 0.20-0.36 s wall; splitting
  chunks smaller adds that per chunk and does not reduce total CPU-hours.
- Blocked-mask colour classes (store union of neighbours) still need one
  lookup per member to update, plus an extra big-Nat `lor` and bit test, so
  no lookup is saved; not implemented.
- Table correctness (`tableCheck`) is a separate, larger cost: measured
  only at q = 3 (about 3.6 s beyond imports); no q = 8 table check was run.
  Representation changes only the lookup part of it.

## Table parse, q = 8 anchor 4200 (4,096 masks, about 4.2 MB of hex)

| representation | wall s | CPU s | peak MB |
|---|---:|---:|---:|
| BST (Duet baseline) | 96.4 | 91.4 | 389 |
| perfect binary tree | 108.4 | 99.5 | 372 |
| packed blocks of 8 | 33.4 | 32.7 | 315 |
| packed blocks of 16 | 68.8 | 59.4 | 295 |
| packed blocks of 32 | 114.1 | 107.5 | 310 |
| packed blocks of 64 | >115 (timeout) | - | - |
| one flat packed Nat | did not finish in 65 min, killed | - | - |

## Chunk C0 (19,252 placements), repeated runs

| representation | kernel s (runs) | CPU s (runs) | peak MB | CPU/1000 pl (median) | kernel/1000 pl (median) |
|---|---|---|---:|---:|---:|
| BST | 12.01, 9.89, 11.51 | 12.39, 11.44, 11.82 | 1041 | 0.614 | 0.598 |
| perfect binary tree | 10.51, 9.53 | 11.91, 11.16 | 1002 | 0.598 | 0.520 |
| packed 8 | 9.91, 9.69 | 10.89, 10.84 | 954 | 0.564 | 0.509 |
| packed 16 | 8.28, 7.70, 8.88, 9.86 | 9.84, 9.36, 10.14, 10.46 | 958 | 0.519 | 0.446 |
| packed 32 | 9.03 | 9.86 | 1027 | 0.512 | 0.469 |

C10 (2,887 placements): BST CPU 1.67, 1.17, 1.28 s; original concrete
`checkChunk` 1.39 s (no measurable abstraction cost); binary tree 1.38;
packed 8: 1.17, 1.17; packed 16: 1.13, 0.95, 1.17. C24 (2,695): BST 1.36,
binary tree 1.21, packed 16: 1.14 CPU s. Peaks 355-374 MB.

## Decision

Loops and soundness are abstract over `find` + `LookupCorrect`.
`MaskTree`/`packedFind` added, block size a generator parameter.
Packed 8 is the q = 8 default on these numbers (parse 33 s vs 91 s CPU,
chunks about 8% less CPU than BST on C0); packed 16 chunks were a little
faster (about 15% less CPU than BST on C0) at 59 s parse, so a
chunk-dominated run should re-measure 8 against 16 on its own machine.
No q = 7 measurement was made. Duet's baseline on their machine was
0.35 CPU s/1000 placements over all of root 0; this VM is slower and
contended, so only ratios here should be carried over, and even those
are one root's sample.

## Phase 2: rotation in production q3-6, peel is the bottleneck

Shared VM, load about 2-3.4, Lean 4.19.0, one Lean at a time, direct
lean with warningAsError.  Rotation lookup (`Checker/Rotate.lean`)
used directly for every q3-6 anchor: paramsCheck once per q
(about 0.3 s file), baseCheck once per anchor, no packed tables.

Clean build, 69 modules: 546.5 s wall / 533.5 s CPU summed, peak
3,735,868 KiB.  Generated files only: q3 7.8 s wall (19 placements),
q4 65.2 s (3,072), q5 96.0 s (5,353), q6 302.8 s (6,053).  Placement
counts do not explain those times; peel does.

Component measurements, q6 anchor 720 (41 roots, G=32, 2,341
placements): chunks alone 11.0 s / 790,372 KiB; peel in one
decide +kernel 90.7 s / 5,661,076 KiB with a literal group, 94.9 s /
5,602,220 KiB with Bool equality and Bool Nodup shapes, and the full
anchor file OOM-killed at 80.5 s / 5,632,908 KiB.  Stabilizer length
decide was not the cause.  One decide per root: peel 81.4 s /
2,272,836 KiB in scratch, full anchor 75.5 s / 2,301,784 KiB in the
clean build.  Kernel cache growth inside one big List reduction is
the mechanism; splitting declares the boundary.  Worst clean file
q6 A756 (10 roots, G=128, 183,296 closure units sum G*|O|^2):
82.3 s / 3,735,868 KiB even split.

q8 extrapolation, labelled: 40 base checks at the one measured
anchor (4200, about 12 s) about 8 min; peel closure 2,212,480 units
vs q6 386,144, about 15-30 min with 2,026 step decides; chunks
3,941,178 placements (PLAN, not recomputed) 37 min CPU at packed C0
0.564 s/1,000, direct rotation plausibly 60-90 min given 0.9-1.0 ms
incremental per unique rotation lookup in a loop.  No real q8 chunk
has run on rotation or hybrid; that A/B, plus peel anchor 2304
(G=128), should be measured before q8 layout is chosen.  No q7
measurement.
