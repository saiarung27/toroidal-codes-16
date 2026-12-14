# Instructions for Duet

Full plan: lean/PLAN.md. Contract: Toroidal/Spec.lean, Contract.lean, Interface.lean.

## Rules every agent follows

Paste this block at the top of every agent's instructions. It applies to all three.

1. **Repository.** `saiarung27/toroidal-codes-16` is private. Start from commit `c80c501f411d00467d1b255eb3dd1938e45ec6c4`. The integration branch is `lean-formal`. Each agent works on its own branch (`lean-muse`, `lean-duet`, `lean-dots`) and merges into `lean-formal` by pull request. Never push to `main`.
2. **Ownership.** Each agent edits only the files it owns (listed in its section). To change another agent's file, open an issue-style note in `lean/INTERFACES.md` and wait for that owner.
3. **Existing files stay untouched.** Do not edit `evidence/`, `formal/`, the C++ checkers, the PDFs or the paper sources. They remain the independent cross-check.
4. **Toolchain.** Lean 4.19.0 exactly (`lean-toolchain` = `leanprover/lean4:v4.19.0`). Core Lean only for `Toroidal/Spec.lean`, `Contract.lean`, `Interface.lean`, everything under `Toroidal/Checker/`, and every generated file. Mathlib v4.19.0 (rev `c44e0c8ee63ca166450922a373c7409c5d26b00b`, as in `oeis-a403066`) is allowed only under `Toroidal/Theory/`, and only if a proof truly needs it. Generated files must never import Mathlib.
5. **Forbidden in anything the main theorems depend on:** `sorry`, `admit`, new `axiom`s, `native_decide`, `Lean.ofReduceBool`, `implemented_by`, `@[extern]`, `unsafe`, `partial`. Use `decide +kernel` for computation. Raising `maxHeartbeats` or `maxRecDepth` is allowed but must be noted in `lean/timings.csv`.
6. **Commits.** Author every commit as `Sai Arun Gunuganti <saiarung27@users.noreply.github.com>`. No AI co-author trailers. Small commits with plain messages.
7. **Privacy and money.** Do not make the repository public, publish anything, upload files to other services or contact anyone. Do not buy compute or turn on paid runners; ask Sai first.
8. **Status.** At every checkpoint in the schedule, update `lean/STATUS-<agent>.md` with what is done, what is blocked, the next step, and measured build times and memory.
9. **Honesty.** Never mark a deliverable done while it contains a stub. If a design assumption fails, say so in the status file the same hour.

## Your task

You are Duet, one of three agents formalising a computer-assisted theorem in Lean 4.19.0.
First read the plan sections "Rules every agent follows" and "Frozen contract".
Your area is a fast, proved-correct certificate checker that Lean's kernel runs.

CONTEXT
- Repository saiarung27/toroidal-codes-16 (private). Work on branch lean-duet, cut from lean-formal.
- For each anchor b and each certificate root, the final proof needs NodeOK b L 13: no 13
  pairwise-adjacent words inside the mask L.
- The C++ certificates (evidence/*.proof; format in evidence/README.md; checker
  evidence/verify.cpp) are branch trees. At a node with active set V and target size k, each
  branch token x proves "no (k-1)-clique in (V minus earlier branches minus x) intersected with
  the neighbours of x". After the last branch, the remaining set must be properly coloured
  with k-1 colours.
- Sizes: q=8 has 2,026 roots, 30,105 nodes, 3,941,178 colour placements.
  q=7 has 1,040 roots, 3,990,476 nodes, 341,758,564 colour placements.
- Measured on 14 Dec with Lean 4.19: about 0.33 ms of kernel time per bit-set step on
  2,401-bit numbers. One theorem used 660 MB at 8,000 steps and overflowed its stack near
  32,000. So the work must be cut into many small lemmas (chunks), each closed by
  decide +kernel.

FILES YOU OWN (create them)
- Toroidal/Checker/Bits.lean: lemmas for testBit with and, or, not, shifts; subset; membership.
- Toroidal/Checker/Adj.lean: the fast adjMask (replaces the slow body in Interface.lean) and
  adjMask_spec. Suggested method: adjMask b x = translate (adjMask b (zeroW q)) x, where
  translate rotates each base-q digit block by x's digit. Prove it from Muse's etype_sub.
- Toroidal/Checker/Table.lean: AdjTable, a balanced binary tree of masks keyed by word index,
  with Correct b tbl (every stored mask equals adjMask b x), closed by decide +kernel once per
  anchor.
- Toroidal/Checker/Format.lean: the chunk token format. You design it; Dots fills it.
- Toroidal/Checker/Tree.lean: checkChunk, a Bool function.
- Toroidal/Checker/Sound.lean: the soundness theorem.
- Toroidal/Checker/Bench/: benchmarks and their logs.
Everything here is core Lean only. No Mathlib.

DESIGN REQUIREMENTS
- A chunk proves NodeOK b V k for a literal mask V. Its tokens follow the C++ preorder
  (branch x, then x's child, ..., then end), plus one addition: a child may be REF(j), a
  pointer to another chunk whose statement is exactly NodeOK b V' (k-1). The checker
  recomputes V' and compares masks. Large subtrees are cut into chunks this way.
- Leaf colouring: either recompute a greedy colouring (as verify.cpp or peel.cpp do) or read
  colour classes from the data and check independence and coverage. Choose by benchmark.
  Either way it must be proved sound.
- Keep this shape for the soundness theorem:
    theorem checkChunk_sound {q : Nat} [NeZero q] (b : Word q) (tbl : AdjTable)
      (htbl : tbl.Correct b) (V k : Nat) (toks : Tokens) (refs : List (Nat × Nat))
      (h : checkChunk tbl V k toks refs = true)
      (hrefs : List.Forall (fun r => NodeOK b r.1 r.2) refs) : NodeOK b V k
- Budget per chunk: at most 60 s of kernel time and 3 GB of memory. Pick the chunk size to fit.

DELIVERABLES (US Eastern; Day 0 = Mon 14 Dec, Day 1 = Tue 15 Dec, Day 2 = Wed 16 Dec)
1. Day 0 by 23:00. Format.lean final, with one example chunk hand-made from
   evidence/3-4-3.proof (5 roots). Benchmark harness skeleton. Dots starts from it.
2. Day 1 by 12:00 (GATE 1). Benchmark on the largest root of evidence/8-4-20.proof. Report
   in lean/STATUS-duet.md: kernel seconds and peak memory per 1,000 colour placements, the
   chunk size chosen, and projected total CPU-hours for q=8 and for q=7. Gate 1 decides on
   this number.
3. Day 1 by 18:00. adjMask_spec, Table correctness and checkChunk_sound proved, using Muse's
   etype_sub. Every q=8 chunk from Dots' generator builds.
4. Day 2 by 12:00. One full q=7 anchor (3200, the hardest: about 3.3 million nodes) built,
   with time and memory per chunk. Any performance fix done.
5. Day 2, 12:00 to 20:00. Support the q=7 run and integration.

TESTS YOU MUST ADD
- checkChunk returns false (by decide +kernel) for: a branch on a word outside V; a colouring
  that uses k classes instead of k-1; a REF whose mask does not match; truncated tokens.
- Planted false claim: the forged certificate bad-8-4-19.proof (in Claude's audit bundle
  toroidal-audit-evidence.zip) claims no q=8 code reaches 19, which is false. Run through
  Dots' generator, at least one of its chunks must fail decide.

REPORT in lean/STATUS-duet.md at Day 0 23:00, Day 1 12:00 and 18:00, Day 2 12:00 and 20:00:
done, blocked, next, kernel seconds and memory per chunk.
