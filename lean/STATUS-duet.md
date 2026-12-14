# STATUS · Duet (chunk checker)

Branch `lean-duet`. Lean 4.19.0, core only. Files compiled with plain `lean` and `LEAN_PATH`
(no lakefile of mine, per the addendum).

## Day 0 · Mon 14 Dec, 23:00 checkpoint (written 17:50 ET)

### Done

- `Toroidal/Checker/Format.lean`: **final** chunk token format. 16-bit tokens `8·payload + tag`
  (`BR x`, `REF j`, `NEW x`, `PUT x`, `END`), C++ preorder, packed 128 per hex literal. Leaves
  list their colour classes (`NEW` opens a class, `PUT` adds to it); the checker verifies
  independence and coverage and that there are at most `k-1` classes. `REF j` points to
  `refs[j] = (V', k-1)`, which the checker compares with the recomputed child mask.
- `Toroidal/Checker/Tree.lean`: `checkChunk tbl V k toks refs : Bool`, written with kernel
  recursors and GMP-backed `Nat` primitives only. Not yet proved sound (see Next).
- `Toroidal/Checker/Table.lean`: `AdjTable` (binary search tree of masks) and the statement
  `AdjTable.Correct b tbl`. Not yet proved for any anchor.
- `Toroidal/Checker/Example343.lean`: all 5 roots of `evidence/3-4-3.proof` as chunks, each
  closed by `decide +kernel`, plus a hand-cut version of root 0 that branches and proves its
  child through `REF 0`.
- `Toroidal/Checker/Test343.lean`: 13 kernel tests. Rejected: a branch outside `V`; a colouring
  with `k` classes instead of `k-1`; a `REF` with the wrong mask, wrong size or a missing entry;
  truncated tokens; trailing tokens; a dependent class; classes that miss a vertex; a reserved
  tag; `k = 0`. Two tight positive cases show the alterations cause the rejections.
- `Toroidal/Checker/Bench/`: reader for the `.proof` files, reference chunker, example writer
  and the harness `run.py` (one file per chunk, CSV of kernel s, wall, CPU, peak memory).

### Measured (this machine: 4 cores, 15 GB; one `lean` process per chunk)

| Run | Chunks | Placements | Kernel s | CPU s | Peak MB |
|---|---:|---:|---:|---:|---:|
| 3-4-3, all 5 roots | 5 | 19 | < 0.01 | 0.7 | 263 |
| 8-4-20, largest root (root 0: anchor 4200, 950 candidates, 3,320 nodes) | 240 | 399,781 | 105.5 | 140.5 | 1,024 |
| same, adjacency table for anchor 4200 (once per anchor) | 1 | – | – | 54.1 | 367 |

- 0.26 kernel s and 0.35 CPU s per 1,000 colour placements on that root, all chunks passing.
  The one 19,901-token chunk took 7.1 s kernel and 1.0 GB; a 59,399-token chunk took 24.1 s
  and 2.3 GB, so memory grows about linearly with chunk size. 20,000 tokens keeps every chunk
  near 1 GB and well inside the 60 s / 3 GB budget; no `--tstack` change was needed at that size.
- **Early projection, not Gate 1 yet:** q=8 about 3.94 M placements, so about 0.4 CPU-hours
  plus 40 tables of about 1 minute. q=7 about 341.8 M placements, so about 33 CPU-hours at the
  q=8 rate, plus 18 tables. The q=7 rate is not measured yet.
- Where the time goes: one adjacency lookup (a 12-level tree walk) costs about 300 µs of kernel
  time, a plain kernel loop step 12 to 25 µs. Lookups are about three quarters of the cost.

### Design assumptions that changed

- The plan quotes 0.33 ms per bit-set step. Bit operations on 2,401 to 4,096-bit numbers are
  not the cost; each kernel reduction step is (about 15 µs), so the design minimises steps.
- Recomputing a greedy colouring in `idx` order fails at 2,363 of the 30,105 q=8 leaves, so
  the C++ first-fit classes are read from the data and checked instead.
- A plain `List Nat` literal of 50,000 numbers overflows the elaborator's stack; packed hex
  blocks elaborate in about 0.6 s. Writing an adjacency table literal takes about 50 s per anchor
  to parse.

### Blocked / missing

- The forged certificate `bad-8-4-19.proof` and the bundle `toroidal-audit-evidence.zip` are
  not in the repository (any branch or history), not in `/mnt/project-files`, and not among the
  project's files. Until someone supplies it, I will add my own planted false claim: a chunk that
  claims no 13-clique in 13 words of the known q=8 code at threshold 19, which must fail.
- Soundness needs Muse's `etype_sub` only for the fast `adjMask`; `checkChunk_sound` itself
  needs only `adjMask_spec` and `Correct`.

### Next (Day 1 by 12:00, Gate 1)

1. Tune chunk size (smaller chunks are cheaper per placement but pay about 0.3 s each to start
   `lean`), try a cheaper table walk, then benchmark the largest q=8 root again and a q=7
   sample from anchor 3200. Report kernel and CPU seconds per 1,000 placements, peak memory, the
   chosen chunk size and projected CPU-hours for q=8 and q=7.
2. Then `checkChunk_sound`, `adjMask_spec` with the fast `adjMask`, and `Correct` per anchor.

### Notes for Dots

- Chunk files need only `import Toroidal.Checker.Tree` plus the anchor's table module. Chunk
  theorems do not import each other: `refs` are literal `(mask, k)` pairs, so chunks build in
  parallel, and the anchor file links them through `checkChunk_sound`.
- Definitions in the checker are `noncomputable` (the code generator does not compile
  recursors); the kernel reduces them normally.
- Example generated output: `python3 Toroidal/Checker/Bench/run.py 8 evidence/8-4-20.proof OUT
  --roots 0 --emit-only` writes one table file and one file per chunk.
