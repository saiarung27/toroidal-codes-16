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

## Takeover Phase 1 · 2026-12-14 evening EST (Muse, by Sai's order)

Sai ordered Muse to take up the Duet and Dots lanes as well. Duet's pushed
format/checker/examples/benchmarks (7d661c2) were integrated onto lean-muse
uncommitted for review; no commit/push/PR yet.

Done: `adjMask_spec` proved (reference body, `Checker/Adj.lean`); abstract
`LookupCorrect` + decidable `tableCheck`/`correct_of_tableCheck`;
`checkChunk_sound` proved with `Toroidal.ListForall` refs; q3 table checks,
end-to-end NodeOK, and a planted false 9-clique claim rejected. Checker
changes flagged: loops take `find : Nat -> Nat` instead of a table type, and
final `Option.rec` factored into `finish` (proof-required). Format, tokens,
loops and fuel unchanged; Example343/Test343 rerun green. Axioms for
`adjMask_spec`, `correct_of_tableCheck`, `checkChunk_sound` and
`anchorExcluded_of_peel` are all `[propext, Classical.choice, Quot.sound]`.
Zero sorries.

Optimization gate (Sai: "Let's optimize"), full numbers in
`Toroidal/Checker/Bench/logs/2026-12-14-optimization.md`: on q8 root 0
sample C0/C10/C24, packed-block tables beat the BST — packed-8 table parse
32.7 CPU s vs BST 91.4, ~8% less chunk CPU; packed-16 ~15% less chunk CPU at
higher parse. Flat single Nat did not finish parsing in 65 minutes.
Soundness is abstract over representation, so this threw away no proof.

BLOCKER, honestly: `tableCheck` kernel cost at q8. q3 (3,888
entry-differences) ~3.6 s; q8 anchor 4200 is 9,449,472 entry-differences,
linear extrapolation ~2.5 h for that anchor on the shared VM (not a q8
measurement). Needs a digit-rotation kernel shape meeting the same
statement before q8 tables. Peel reference `adjMask` cost at q8 is also
unmeasured. No q7 generation.

Compute: $0 route only, no paid compute/runners (Sai agreed "Cool"/"Sure" to
$0 first, not to spend). His Mac is a 2017 MacBook Pro on Ventura 13.7.8,
not an 8+ core/32 GB machine — do not propose it as a fast q7 route.
Splitting into tiny chunks does not reduce total CPU-hours; it trades
startup overhead (~0.20-0.36 s/chunk measured) for memory, parallelism and
resume. Next gate: rotation table check, then chunk-size + lookup
benchmarks on a real q7 sample, then honest $0 options (optimization,
shared VM slow/resumable, Mac slow, GitHub included minutes/sharding if
eligible).

## Phase 2 rotation + generator · 2026-12-14 night EST (Muse)

`Toroidal/Checker/Rotate.lean` is in the tree and used in production
q3-6: paramsCheck once per q, baseCheck once per anchor,
`correct_of_baseCheck` giving the same `LookupCorrect` the packed
table met.  No packed tables q3-6 (14,497 placements total); hybrid
q8 A/B is later and still unmeasured on a real chunk.  Repo regression
`Toroidal/Checker/TestRotate.lean`: real q3 params/base pass,
LookupCorrect, hybrid entries accept the rotation, planted wrong
base / pattern / full / entry-0 all rejected in the kernel.

Checker change, flagged: peel parameterized over a proved mask
function (see STATUS-muse.md); chunk format, tokens, loops, soundness
unchanged.  Generic REF linking implemented in the generator and
tested: q4 forced limit 500 (63 chunks, 14 refs, max 499 tokens),
anchor 144 green, 25.4 s / 1.41 GB.  Production q3-6 is one chunk per
root, 0 refs.

Measured honestly: rotation was not the q3-6 bottleneck.  q6 A720
chunks alone 11.0 s wall / 0.79 GB; its peel in one decide 5.6 GB and
the full file OOM-killed.  Per-root peel decides fixed memory
(2.3 GB).  Clean q3-6 build numbers and the q8 estimate (base checks
about 8 min, peel 15-30 min, chunks the open term: 37 min CPU at the
packed C0 rate, direct rotation plausibly 60-90 min) are in
STATUS-dots.md and the optimization log.  No q7, no q8 generation yet.

## Phase 3 q = 8 A/B and build · 2026-12-14 night EST (Muse)

The real-chunk rotation-versus-hybrid A/B is done (full table in the
optimization log): A2176 19,979-token chunk 23.431 CPU s / 1,975,136
KiB rotation against 9.677 / 885,628 hybrid; small-chunk group 16.950
against 8.282.  Table parse about 35 CPU s and `rotateEntriesCheck`
about 6 CPU s per anchor, so production uses the hybrid only at or
above 100,000 placements (A1737, A2176, A2184) and rotation elsewhere;
soundness and chunk format unchanged, `LookupCorrect` either way.

`maxMin8` proved, axioms `[propext, Classical.choice, Quot.sound]`;
clean build and counts in STATUS-dots.md.  One generator fix: a
325-ref conjunction exceeds default maxRecDepth, so
`set_option maxRecDepth 4096 in` above 240 refs/roots only, noted in
timings.csv.  Forged bad-8-4-19.proof still missing; planted false
`IsCode c8 20` fails in scratch, earlier planted tests green.  No
q = 7 sample (no zstd on this VM); q = 7 chunks about 39 CPU hours
here by labelled extrapolation from the q = 8 hybrid rate, not a
measurement.
