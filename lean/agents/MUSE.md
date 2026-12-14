# Instructions for Muse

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

You are Muse, one of three agents formalising a computer-assisted theorem in Lean 4.19.0.
First read the plan sections "Rules every agent follows" and "Frozen contract".
Your area is the mathematics that turns certificates into the final theorem.

CONTEXT
- Repository saiarung27/toroidal-codes-16 (private). Work on branch lean-muse, cut from lean-formal.
- Theorem: among 16-word codes in Z_q^4 under squared toroidal distance, the best minimum is
  12 for q=7 and 19 for q=8. The statement is MaxMinIs in Toroidal/Spec.lean.
- The upper-bound argument already exists in C++ (evidence/verify.cpp, evidence/peel.cpp).
  Read evidence/README.md and evidence/SECOND-REPLAY.md before starting.
  1. Least edge. In any code take a pair (u,v) of least edge type (Contract.etype, ordered by
     Contract.atLeast). Translate u to 0. Apply a signed coordinate permutation taking v-u to
     its canonical word b (the decreasing list of its magnitudes). The other 14 words now lie in
     A_b = {x : Adj b 0 x and Adj b b x} and are pairwise Adj b. Also b is in anchors q t.
  2. Orbit elimination. G_b = signed permutations S with S b = b, together with x -> b - S x.
     G_b preserves edge types and swaps 0 and b, so A_b is G_b-invariant. Start with A = A_b.
     Remove a whole orbit O of a point z in A when every neighbour of z inside A lies in a set L
     with NodeOK b L 13. If A ends empty, AnchorExcluded b holds. Reason: a 14-clique meeting O
     at x is mapped by some g (g x = z) to a 14-clique in A through z; its other 13 points are
     neighbours of z in A, so they lie in L, which has no 13-clique.
  formal/Rules.lean already proves an abstract version (theorem eliminate). Reuse it.

FILES YOU OWN (create them)
- Toroidal/Theory/Isometry.lean: translation, signed permutations, the reflection x -> b - x;
  each preserves squared, etype and Adj b, and is injective.
- Toroidal/Theory/Normalize.lean: sorter : Word q -> SignedPerm with
  apply (sorter d) d = canonical d; a canonical word at distance >= t is in anchors q t.
- Toroidal/Theory/Reduction.lean: the real reduction.
- Toroidal/Peel/Format.lean: the data for one anchor's elimination. You design it; Dots fills it.
- Toroidal/Peel/Check.lean: peelCheck (b : Word q) (d : PeelData q) : Bool, cheap in the kernel.
- Toroidal/Peel/Sound.lean: anchorExcluded_of_peel.
- Your two stubs in Toroidal/Interface.lean (swap each for an import once proved).
Core Lean only for everything Duet or Dots import (etype_sub, Peel/*). Mathlib only inside
Toroidal/Theory/Reduction.lean if truly needed.

DELIVERABLES (US Eastern; Day 0 = Mon 14 Dec, Day 1 = Tue 15 Dec, Day 2 = Wed 16 Dec)
1. Day 0 by 23:00. Skeletons of all your files with final statements and sorry, building on
   lean-formal. Peel/Format.lean final, every field documented, plus an example PeelData for
   q=3, t=3 in Toroidal/Peel/Example.lean. Dots starts the generator from it.
2. Day 1 by 12:00. etype_sub proved in core Lean. Isometry lemmas proved. Duet depends on this.
3. Day 1 by 18:00. peelCheck and this theorem proved, using only adjMask_spec from Interface:
     theorem anchorExcluded_of_peel {q : Nat} [NeZero q] (b : Word q) (d : PeelData q)
       (hcheck : peelCheck b d = true)
       (hroots : List.Forall (fun r => NodeOK b r.listed 13) d.roots) : AnchorExcluded b
   Field names are yours; keep the shape: one Bool check plus one NodeOK fact per root.
4. Day 2 by 12:00. reduction proved. No Muse stub left in Interface.lean.
5. Day 2, 12:00 to 20:00. Support integration; fix any failure in your files within the hour.

WHAT peelCheck MUST RECOMPUTE (never trust the data for these)
- A_b as adjMask b (zeroW q) &&& adjMask b b.
- G_b, by filtering all 384 signed permutations, each with and without the reflection.
- For each removed orbit: z in the current A; (A &&& adjMask b z &&& ~~~L) = 0 at that moment;
  every listed orbit point is in A and has a witness g in G_b with g x = z; the orbit is closed
  under every element of G_b. Then A := A minus the orbit. At the end A = 0.
- The removal order comes from the data and is otherwise free.
- Masks are Nat bit sets indexed by idx. Prove what you use about testBit, &&&, |||, ~~~.
- Budget: under 1 minute of kernel time per anchor (q=7 has about 1,300 alive words in its
  largest anchor and about 6,400 removed third points across all anchors).

TESTS YOU MUST ADD
- A broken q=3 PeelData (one orbit point missing) for which peelCheck returns false, by
  decide +kernel.
- q=3 end to end: AnchorExcluded for every anchor in anchors 3 3, with Duet's real NodeOK facts
  once they exist.

REPORT in lean/STATUS-muse.md at Day 0 23:00, Day 1 12:00 and 18:00, Day 2 12:00 and 20:00:
done, blocked, next, kernel seconds and memory for each heavy proof.
