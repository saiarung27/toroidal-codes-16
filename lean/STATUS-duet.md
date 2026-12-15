# STATUS · Duet (chunk checker)

Branch `lean-duet`. Lean 4.19.0, core only. Files compiled with plain `lean` and `LEAN_PATH`
(no lakefile of mine, per the addendum).

## Day 1 · Tue 15 Dec, 12:00 checkpoint, GATE 1 (written Mon 14 Dec, 21:45 ET)

### Gate 1 numbers

Same machine (4 cores, 15 GB), one `lean` process per chunk, 3 in parallel. Every chunk passed
`decide +kernel`. Kernel s is Lean's "type checking took"; CPU s and peak memory are per process.

| Run | Chunk limit | Chunks | Placements | Kernel s / 1,000 pl. | CPU s / 1,000 pl. | Peak MB | Max kernel s |
|---|---:|---:|---:|---:|---:|---:|---:|
| 8-4-20 largest root (root 0, anchor 4200) | 20,000 tokens | 240 | 399,781 | 0.264 | 0.351 | 1,024 | 7.1 |
| same root | 5,000 tokens | 314 | 399,781 | 0.268 | 0.385 | 567 | 2.3 |
| 7-4-13 anchor 3200, roots 12 and 7 (candidate sets of 714 and 755 words) | 20,000 tokens | 2,565 | 10,099,472 | 0.282 | 0.331 | 914 | 7.0 |

Adjacency table per anchor (written once, parsed once): q=8 anchor 4200 54.1 s CPU, 367 MB;
q=7 anchor 3200 18.4 s CPU, 373 MB.

**Chunk size: 20,000 tokens.** Kernel cost per placement is the same at 5,000 and 20,000 tokens,
but each `lean` process costs about 0.2 s to start, so smaller chunks cost about 10% more CPU.
At 20,000 tokens every chunk stays under 1.1 GB and 7.1 s of kernel time, far inside the
60 s / 3 GB budget. Use 5,000 only if memory per process matters more than CPU.

**Projected totals (chunks plus tables, at the rates above, one core):**

- q=8: 3,941,178 placements x 0.351 s / 1,000 = about 0.4 CPU-hours, plus 40 tables x about
  1 minute, so about **1.0 CPU-hour** in all.
- q=7: 341,758,564 placements x 0.331 s / 1,000 = about 31.4 CPU-hours, plus 18 tables of about
  20 s, so about **32 CPU-hours** in all, about 8 hours of wall time on these 4 cores. Anchor 3200
  is most of it: going by its share of the certificate, about 310 M placements, so about 29
  CPU-hours (about 7 to 8 hours on 4 cores) for the Day 2 anchor.
- Not included: proving `AdjTable.Correct` for each anchor (not measured yet) and building the
  anchor files that link chunks through `checkChunk_sound`.

### Things Dots and Sai should know before q=7

- **Generated source size.** The q=7 sample wrote 45 MB of Lean for 10.1 M placements, about
  4.5 KB per 1,000 placements, so all of q=7 would be about 1.5 GB of generated `.lean` in about
  87,000 chunk files (q=8 about 18 MB). Generating them on the build machine instead of
  committing them may be wiser.
- The q=7 cut gives many small chunks (median about 2,500 tokens, since a subtree that is just
  over the limit is cut whole). That is why the chunk count is high; it costs startup time but
  not kernel time.

### Handover to Muse (Mon 14 Dec, 21:15 ET)

Sai answered: Muse has already pushed the work. So the proof work (`adjMask_spec`, table
correctness, `checkChunk_sound`) and the later q=7 build belong to Muse, on `lean-muse`. Duet
stops here and adds nothing more to the checker. What Duet leaves: the chunk format, checker,
3-4-3 examples and tests, the benchmark harness, and the Gate 1 numbers and 20,000-token chunk
size above, all on `lean-duet` up to this commit.

### Earlier open question to Sai (asked in the thread, 21:30 ET)

Commit 2bdb342 on `lean-muse` (20:21 ET) says Sai moved the Duet and Dots lanes to Muse, and it
holds Muse's versions of the Duet files with `adjMask_spec` and `checkChunk_sound` proved. I have
not seen that instruction myself, so I asked Sai whether Duet continues. Until he answers I am
not writing those proofs again and not touching `lean-muse`. The numbers above come from Duet's
own checker on `lean-duet` (7d661c2); Muse's changes (loops taking `find : Nat -> Nat`, the
`finish` split) are not in them.

### Logs

`Toroidal/Checker/Bench/logs/`: `2026-12-14-8-4-20-root0-limit5000.{csv,log}` and
`2026-12-14-7-4-13-anchor3200-roots12-7.{csv,log}` (per-chunk tokens, placements, kernel s,
wall, CPU and peak memory).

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
