# Lean plan: toroidal-codes-16 in two days

14 December 2026 · Sai Arun Gunuganti

Correction, 15 December 2026: core Lean 4.19 has no `List.Forall` (it is Mathlib). The per-fact lists use `Toroidal.ListForall` from `Toroidal/Util/ListForall.lean`, and `anchorExcluded_of_peel` takes `∀ r ∈ d.roots, NodeOK b r.listed 13`, with `nodeOK_of_forall` converting from `ListForall`. Also from 14 December, Muse carries the Duet and Dots lanes on `lean-muse`, by Sai's decision.

Repository copy of the working plan. The three contract files below are committed under `Toroidal/`; their sha256 values must match.

## Goal and definition of done

By the end of Day 2, Lean itself proves that the largest possible minimum squared distance for 16 words is 12 over Z\_7^4 and 19 over Z\_8^4, with no C++ in the trusted path. Three agents work in parallel and merge into one integration branch, `lean-formal`, of `saiarung27/toroidal-codes-16`. Each owns its own files.

The work is done when all of these hold on one commit:

- [ ] `Toroidal.maxMin8 : MaxMinIs 8 19` is proved in Lean 4.19.0, checked by the kernel
- [ ] `Toroidal.maxMin7 : MaxMinIs 7 12` is proved the same way
- [ ] `Toroidal.maxMin3` to `maxMin6` prove the four known Table 2 values (2, 4, 6, 12) as calibrations
- [ ] The audit script requires each main theorem's axioms to be exactly `[propext, Classical.choice, Quot.sound]` or a subset, with no `sorryAx` and no `Lean.ofReduceBool`
- [ ] Kernel replay of every project declaration passes, as in `oeis-a403066/audit/Replay.lean`
- [ ] Each main theorem's printed type matches the frozen statement in `Toroidal/Spec.lean` character for character
- [ ] Two deliberately false statements (`MaxMinIs 8 20` and `MaxMinIs 7 13`) fail to build
- [ ] One command, `bash audit/lean.sh`, reruns everything from a clean checkout and archives the log
- [ ] The existing C++ checkers and evidence stay untouched, as an independent cross-check

The end-of-Day-1 target is narrower: q=8 fully proved, and the q=7 compute measured and started.

## How the proof is built and why the work is split this way

Lean will check the same certificate the C++ programs check, in four layers, and each agent owns its layers end to end. Muse proves the mathematics, Duet makes the kernel check fast and proves it sound, and Dots turns the certificates into Lean and runs everything.

```text
C++ certificates (evidence/*.proof, unchanged)
   -> Dots: generator (chunks, AdjTables, PeelData; deterministic, not trusted)
   -> Duet: chunk checker (checkChunk + soundness)          proves NodeOK b L 13
   -> Muse: orbit elimination (peelCheck + soundness)       proves AnchorExcluded b
   -> Muse: reduction (least edge, normalise to b)          no anchor fits, so no code
   -> Main: MaxMinIs q d (maxMin7, maxMin8, maxMin3..6)  <-  Dots: lower bounds (codes by decide)
All of it rests on the frozen base: Toroidal/Spec.lean, Contract.lean, Interface.lean (core Lean).
```

The certificates flow through Dots' generator into Duet's checker, whose results feed Muse's two theorems and then the final statement. All of it rests on the frozen base.

| Agent | Owns | First deliverable others wait on | Estimated work |
| --- | --- | --- | --- |
| Muse | Symmetries, reduction, orbit elimination | `etype_sub`, Tue 12:00 | 3–4 five-hour windows |
| Duet | Adjacency masks, chunk checker, soundness, benchmarks | Gate 1 benchmark, Tue 12:00 | 3–4 five-hour windows |
| Dots | Branch, generator, lower bounds, CI, audit, q=7 run, README | Branch tonight; q=8 end to end, Tue 18:00 | 3–4 windows, plus watching the q=7 run |

The split is equal in effort, not in lines. Muse's proofs are the hardest per line, Duet carries the performance risk, and Dots has the most moving parts.

## Frozen contract: Spec.lean, Contract.lean and Interface.lean

These three files are the only shared code at the start. All three agents build against them, so nobody waits on anybody. I compiled all three with Lean 4.19.0 (core only, no mathlib) on 14 December. The checks below passed:

- `anchors 7 13` has 18 words and `anchors 8 20` has 40, matching the 18 and 40 pair types in the C++ proof
- `etype` of 0000 to 4111 over Z\_8 is (19, 2121), as in `verify.cpp`
- `IsCode c8 19` and `¬ IsCode c8 20` both close by `decide +kernel` in 0.4 s

Rules for these files: nobody edits `Spec.lean` or `Contract.lean` after Day 0 without sign-off from all three agents. `Spec.lean` is the trusted statement, and the final theorems must print exactly these types. `Contract.lean` holds shared definitions only. `Interface.lean` holds the cross-agent interface as `sorry` stubs. Each stub names its owner and deadline. When the real proof lands, the owner swaps the stub for an `import` of their module, keeping the same name and statement. All three files use core Lean only.

**Toroidal/Spec.lean** (sha256 535189d3…47b6c5)

```lean
/-! Frozen statement. Changing this file needs sign-off from all three agents. Core Lean only. -/
namespace Toroidal

/-- A word of length four over Z_q. -/
abbrev Word (q : Nat) := Fin q × Fin q × Fin q × Fin q

/-- Shorter circular difference between two residues. -/
def mag {q : Nat} (x y : Fin q) : Nat :=
  let a := x.val - y.val + (y.val - x.val)
  min a (q - a)

/-- Squared shorter circular difference. -/
def term {q : Nat} (x y : Fin q) : Nat := mag x y * mag x y

/-- Squared toroidal distance. -/
def squared {q : Nat} (x y : Word q) : Nat :=
  term x.1 y.1 + term x.2.1 y.2.1 + term x.2.2.1 y.2.2.1 + term x.2.2.2 y.2.2.2

/-- Sixteen distinct words, every pair at squared distance at least `t`. -/
def IsCode {q : Nat} (c : List (Word q)) (t : Nat) : Prop :=
  c.length = 16 ∧ c.Nodup ∧ c.Pairwise (fun x y => t ≤ squared x y)

/-- The largest possible minimum squared distance of a 16-word code in Z_q^4 is exactly `d`. -/
def MaxMinIs (q d : Nat) : Prop :=
  (∃ c : List (Word q), IsCode c d) ∧ ∀ c : List (Word q), ¬ IsCode c (d + 1)

end Toroidal
```

**Toroidal/Contract.lean** (sha256 8271c557…8c0c75)

```lean
import Toroidal.Spec
/-! Shared definitions. Frozen at Day 0. Core Lean only. No theorems here. -/
namespace Toroidal

/-- Base-q number of a word, first coordinate most significant. -/
def idx {q : Nat} (x : Word q) : Nat :=
  ((x.1.val * q + x.2.1.val) * q + x.2.2.1.val) * q + x.2.2.2.val

/-- Insert into a list kept in decreasing order. -/
def insDesc (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if b ≤ a then a :: b :: l else b :: insDesc a l

/-- Sort into decreasing order. -/
def sortDesc : List Nat → List Nat
  | [] => []
  | a :: l => insDesc a (sortDesc l)

/-- Read a digit list in base q, most significant first. -/
def digits (q : Nat) (l : List Nat) : Nat := l.foldl (fun acc d => acc * q + d) 0

/-- Edge type: squared distance, then the number of the decreasing magnitude list. -/
def etype {q : Nat} (x y : Word q) : Nat × Nat :=
  (squared x y, digits q (sortDesc [mag x.1 y.1, mag x.2.1 y.2.1, mag x.2.2.1 y.2.2.1, mag x.2.2.2 y.2.2.2]))

/-- Type `s` is at least `h`: larger distance, or equal distance and smaller-or-equal number. -/
def atLeast (h s : Nat × Nat) : Bool := decide (h.1 < s.1) || (h.1 == s.1 && decide (s.2 ≤ h.2))

def zeroW (q : Nat) [NeZero q] : Word q := (0, 0, 0, 0)

/-- Coordinatewise difference `y - x` in Z_q^4. -/
def subW {q : Nat} (y x : Word q) : Word q :=
  (y.1 - x.1, y.2.1 - x.2.1, y.2.2.1 - x.2.2.1, y.2.2.2 - x.2.2.2)

/-- Every word, in increasing `idx` order. -/
def allWords (q : Nat) : List (Word q) :=
  (List.finRange q).flatMap fun a => (List.finRange q).flatMap fun b =>
    (List.finRange q).flatMap fun c => (List.finRange q).map fun d => (a, b, c, d)

/-- `b` equals the decreasing list of its own magnitudes. -/
def isCanonical {q : Nat} [NeZero q] (b : Word q) : Bool :=
  sortDesc [mag 0 b.1, mag 0 b.2.1, mag 0 b.2.2.1, mag 0 b.2.2.2] ==
    [b.1.val, b.2.1.val, b.2.2.1.val, b.2.2.2.val]

/-- Canonical anchor words at squared distance at least `t` from zero. -/
def anchors (q t : Nat) [NeZero q] : List (Word q) :=
  (allWords q).filter fun b => isCanonical b && decide (t ≤ squared (zeroW q) b)

/-- Adjacency under anchor `b`: edge type at least that of the edge from zero to `b`. -/
def Adj {q : Nat} [NeZero q] (b x y : Word q) : Prop :=
  atLeast (etype (zeroW q) b) (etype x y) = true

/-- No `k` distinct, pairwise adjacent words all lying in `S`. -/
def CliqueFree {q : Nat} [NeZero q] (b : Word q) (S : Word q → Prop) (k : Nat) : Prop :=
  ∀ c : List (Word q), c.Nodup → (∀ x ∈ c, S x) → c.Pairwise (Adj b) → c.length < k

/-- Membership in a bit mask indexed by `idx`. -/
def InMask {q : Nat} (m : Nat) (x : Word q) : Prop := m.testBit (idx x) = true

/-- The common neighbourhood of `0` and `b` holds no 14 mutually adjacent words. -/
def AnchorExcluded {q : Nat} [NeZero q] (b : Word q) : Prop :=
  CliqueFree b (fun x => Adj b (zeroW q) x ∧ Adj b b x) 14

/-- No `k`-clique inside the mask `V`. Duet's chunk lemmas prove facts of this shape. -/
def NodeOK {q : Nat} [NeZero q] (b : Word q) (V k : Nat) : Prop := CliqueFree b (InMask V) k

end Toroidal
```

**Toroidal/Interface.lean** (sha256 86b82d4a…135d7a12). It holds three stubs: two for Muse, one for Duet. The `adjMask` body is a slow but correct reference, so everyone can build and test against it on Day 0.

```lean
import Toroidal.Contract
/-! Cross-agent interface. Starts as stubs. When an owner's real theorem lands, the owner
replaces its stub here by `import` of the real module (same name, same statement). -/
namespace Toroidal

/-- Owner: Muse. Due Day 1, 12:00. Edge types are translation invariant. Core Lean only. -/
theorem etype_sub {q : Nat} [NeZero q] (x y : Word q) :
    etype x y = etype (zeroW q) (subW y x) := by
  sorry

/-- Owner: Muse. Due Day 2, 12:00. Excluding every anchor excludes every code. -/
theorem reduction (q t : Nat) [NeZero q] (ht : 0 < t)
    (h : ∀ b ∈ anchors q t, AnchorExcluded b) : ∀ c : List (Word q), ¬ IsCode c t := by
  sorry

/-- Owner: Duet. Due Day 1, 18:00. Adjacency mask of `x` under anchor `b`. This body is the
slow reference; Duet replaces it with the fast version. Users rely only on `adjMask_spec`. -/
def adjMask {q : Nat} [NeZero q] (b x : Word q) : Nat :=
  (allWords q).foldl
    (fun m y => if atLeast (etype (zeroW q) b) (etype x y) then m ||| (1 <<< idx y) else m) 0

/-- Owner: Duet. Due Day 1, 18:00. -/
theorem adjMask_spec {q : Nat} [NeZero q] (b x y : Word q) :
    InMask (adjMask b x) y ↔ Adj b x y := by
  sorry

end Toroidal
```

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

## Muse: theory (reduction and orbit elimination)

Muse owns the mathematics: the symmetry argument, the closest-pair reduction and the orbit-elimination theorem. Its first proof, `etype_sub`, unblocks Duet by Day 1 noon. Copy the block below into Muse after the shared rules.

```markdown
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
       (hroots : ∀ r ∈ d.roots, NodeOK b r.listed 13) : AnchorExcluded b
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
```

## Duet: Lean checker and its correctness proof

Duet owns the part that decides whether two days is enough. It builds the checker Lean's kernel runs millions of times and proves it correct. Its noon benchmark on Day 1 is Gate 1. Copy the block below into Duet after the shared rules.

```markdown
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
      (hrefs : ListForall (fun r => NodeOK b r.1 r.2) refs) : NodeOK b V k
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
```

## Dots: data generator, build pipeline and compute

Dots owns everything that is not a proof: the branch, the build, the generator that turns C++ certificates into Lean, the q=7 compute run and the audit script. Dots also merges pull requests into `lean-formal`. Copy the block below into Dots after the shared rules.

```markdown
You are Dots, one of three agents formalising a computer-assisted theorem in Lean 4.19.0.
First read lean/PLAN.md, sections "Rules every agent follows" and "Frozen contract".
Your area is the pipeline: data generation, build, compute, audit and calibration.
You also review and merge pull requests into lean-formal once CI is green.

CONTEXT
- Repository saiarung27/toroidal-codes-16 (private). Branches lean-formal (integration) and
  lean-dots (yours) already exist, cut from c80c501f411d00467d1b255eb3dd1938e45ec6c4 plus the
  plan commit. lean-formal already holds lean/PLAN.md and the three contract files.
- Certificates: evidence/*.proof, little-endian u16 streams, format in evidence/README.md
  ("Why the certificates prove impossibility"). evidence/7-4-13.proof is restored from
  7-4-13.proof.zst by evidence/restore.sh. evidence/peel.cpp holds the orbit-elimination order
  logic you must port. evidence/second.log has the expected counts.
- Formats: Muse defines PeelData (Toroidal/Peel/Format.lean); Duet defines chunks
  (Toroidal/Checker/Format.lean). Both are posted by Day 0, 23:00.
- The generator is outside the trusted base: anything it gets wrong fails to type-check.
  It must still be deterministic, so output can be compared byte for byte.

FILES YOU OWN
- lakefile.toml, Toroidal.lean (root), .github/workflows/lean.yml
- Toroidal/Spec.lean, Contract.lean, Interface.lean are already on lean-formal. Check their
  sha256 values against lean/PLAN.md; after that, owners edit only their own stubs.
- Toroidal/Witness.lean (lower bounds) and Toroidal/Main.lean (final theorems)
- Toroidal/Gen/** (generated; commit only q=3..6 and q=8; q=7 is generated at build time)
- tools/gen/*.py (Python 3, standard library only), audit/lean.sh, audit/Replay.lean
- lean/INTERFACES.md, lean/timings.csv, lean/STATUS-dots.md
- README section "Lean verification", on Day 2 only

DAY 0 (Mon 14 Dec), BY 23:00
1. On lean-dots add lakefile.toml, a root Toroidal.lean, and a CI job running lake build with
   -DwarningAsError=true (stub warnings allowed only from Interface.lean until Day 2 noon).
   The repository already pins lean-toolchain to leanprover/lean4:v4.19.0. Pin actions by
   SHA and set persist-credentials: false, as in the existing workflow. Merge into
   lean-formal, then tell Muse and Duet the build is ready.
2. Toroidal/Witness.lean: IsCode proofs for the q=7 and q=8 codes and for the q=3..6
   calibration codes (the YES lines in evidence/3-4-2.out, 4-4-4.out, 5-4-6.out, 6-4-12.out),
   each by decide +kernel, plus not IsCode at the next threshold for the q=7 and q=8 codes.

DAY 1 (Tue 15 Dec)
3. 10:00 to 14:00. tools/gen/ reads a .proof file and emits, per anchor: the AdjTable and its
   correctness lemma; the chunks (Duet's format, chunk size from Gate 1); the PeelData (port
   peel.cpp's elimination order); and Anchor.lean proving AnchorExcluded with Muse's theorem.
   Cross-check roots, nodes and third points against evidence/second.log
   (q=8: 2,026 roots, 30,105 nodes, 12,126 third points; q=7: 1,040, 3,990,476 and 6,407).
   Write a sha256 of all generated output to lean/timings.csv.
4. By 18:00 (GATE 2). Toroidal.maxMin3, maxMin4, maxMin5, maxMin6 and maxMin8 build end to
   end; only Muse's reduction may still be a stub. Record wall time, CPU time and peak memory
   per anchor in lean/timings.csv.
5. By 20:00. Send Sai a q=7 compute proposal with numbers (cores, hours, cost), ranked:
   Sai's own machine if it has 8 or more cores and 32 GB; a paid GitHub larger runner (only
   with Sai's approval); or sharded private runners (check the monthly minutes and the 500 MB
   artifact quota first; all chunk .olean files must end up on one machine for the final
   theorem).

DAY 2 (Wed 16 Dec)
6. By 08:00. Start the q=7 build on the agreed machine with lake build -j <cores>, logging the
   time of every chunk. Restart from the last finished chunk if interrupted.
7. audit/lean.sh, modelled on oeis-a403066/audit/verify.sh:
   - fresh build into a temporary directory with -DwarningAsError=true
   - exact axiom lines for maxMin3..maxMin8: each a subset of [propext, Classical.choice,
     Quot.sound]; fail on sorryAx or Lean.ofReduceBool
   - #check output of each maxMin theorem compared with the expected statement text
   - kernel replay (port oeis-a403066/audit/Replay.lean); full replay for q <= 6 and q = 8;
     q=7 replay on the same machine as its build
   - grep: no sorry, admit, axiom, native_decide, implemented_by, extern, unsafe or partial
     anywhere under Toroidal/
   - two planted failures that must fail to build: IsCode c8 20, and the q=8 t=19 chunks
     generated from bad-8-4-19.proof (in Claude's audit bundle toroidal-audit-evidence.zip)
   - the existing bash verify.sh still passes
8. By 20:00. Everything merged on lean-formal. Tag lean-v1-rc. Full log in
   lean/audit-2026-12-16.txt. README section "Lean verification" with a where-to-inspect
   table like oeis-a403066. Hand over for the final check.

REPORT in lean/STATUS-dots.md at Day 0 23:00, Day 1 12:00 and 18:00, Day 2 12:00 and 20:00.
```

## Two-day schedule, gates and handoffs

The plan runs from tonight, Mon 14 Dec, to the final check on Wed 16 Dec at 20:00 Eastern. Three gates decide whether q=7 is in scope.

| Agent | Milestone | Due (US Eastern) |
| --- | --- | --- |
| Muse | Skeletons, PeelData format | Mon 14 Dec 23:00 |
| Muse | etype_sub proved | Tue 15 Dec 12:00 |
| Muse | Orbit elimination proved | Tue 15 Dec 18:00 |
| Muse | Reduction proved | Wed 16 Dec 12:00 |
| Duet | Chunk format, example | Mon 14 Dec 23:00 |
| Duet | Gate 1: kernel benchmark | Tue 15 Dec 12:00 |
| Duet | Checker soundness proved | Tue 15 Dec 18:00 |
| Duet | q=7 anchor 3200 built | Wed 16 Dec 12:00 |
| Dots | Build setup, lower bounds | Mon 14 Dec 23:00 |
| Dots | Generator done | Tue 15 Dec 14:00 |
| Dots | Gate 2: q=8 end to end | Tue 15 Dec 18:00 |
| Dots | q=7 compute proposal to Sai | Tue 15 Dec 20:00 |
| Dots | q=7 kernel run starts | Wed 16 Dec 08:00 |
| Dots | Tag lean-v1-rc | Wed 16 Dec 20:00 |
| Everyone | Final check | Wed 16 Dec 20:00 |

Day 0 sets up the shared branch and formats so nobody waits on anybody on Tuesday morning.

- **Gate 1, Tue 12:00.** Duet's benchmark gives the real kernel cost. Go for q=7 in the kernel if the projection is at most about 60 CPU-hours and Sai has a machine for it. Otherwise q=7 takes the labelled fallback in "Risks and fallbacks".
- **Gate 2, Tue 18:00.** q=3 to q=6 and q=8 build end to end, with only `reduction` still a stub. By 20:00 Dots sends Sai the q=7 compute proposal, and Sai picks the machine.
- **Gate 3, Wed 12:00.** No stub left anywhere. The q=7 run has been going since 08:00.

**Handoffs.** Every merge into `lean-formal` goes through a pull request that Dots merges once CI is green. A broken build on `lean-formal` is fixed or reverted within the hour by whoever caused it.

## Final check with everything in one place

The final check runs on the tag `lean-v1-rc` once all three agents report done, at the latest Wed 16 Dec, 20:00. Bring me the tag, `lean/audit-2026-12-16.txt`, the q=7 build log, and the three `STATUS` files. I then run these steps in order and give a verdict of READY FOR HUMAN REVIEW or a list of fixes:

1. **Statement integrity.** Clean clone of the tag. `Spec.lean` still has sha256 535189d3…47b6c5. `Interface.lean` holds no stub. Every `maxMin` theorem prints exactly the Spec statement.
2. **Axioms and forbidden constructs.** `#print axioms` for `maxMin3` to `maxMin8` gives a subset of `[propext, Classical.choice, Quot.sound]`. Nothing under `Toroidal/` uses `sorry`, `native_decide`, `Lean.ofReduceBool`, new axioms, `extern`, `implemented_by`, `unsafe` or `partial`.
3. **Rebuild and replay.** `bash audit/lean.sh` from scratch, with full kernel replay for q ≤ 6 and q = 8. q=7 is too large for my workspace (2 cores), so for q=7 I check the build machine's log and replay, then rebuild here a random 1% of its chunks plus every non-chunk file.
4. **Agreement with the C++ proof.** Lean's counts must equal the certificate's: 2,026 roots and 30,105 nodes for q=8; 1,040 roots and 3,990,476 nodes for q=7; 12,126 and 6,407 removed third points.
5. **Mutation tests.** Each must break the build: colouring with k classes in `checkChunk` (the soundness proof must stop compiling); one deleted chunk; the forged `bad-8-4-19.proof` chunks; `IsCode c8 20`; `term` changed to drop the `min`.
6. **Old evidence untouched.** `bash verify.sh` and `bash evidence/regenerate.sh` still pass. No file under `evidence/` or `formal/` changed.
7. **Paper and README.** The Theorem 6 credit and other referee fixes are in. The AI disclosure names what Muse, Duet, Dots, Codex and Claude each did. The README has a "Lean verification" section in the `oeis-a403066` style.

## Risks and fallbacks

The biggest risk is the q=7 kernel run. My estimate is 35–60 CPU-hours, and Gate 1 replaces that range with a measured figure. q=8 by Tuesday night is the realistic must-have; q=7 by Wednesday night depends on Gate 1 and on compute.

| Risk | Early sign | Fallback |
| --- | --- | --- |
| Kernel cost per colour placement well above 0.5 ms, so q=7 needs more than about 60 CPU-hours | Gate 1, Tue 12:00 | Ship q=8 and q=3..6 fully in Lean on Wed. For q=7, ship Lean theory plus the C++ certificate check, clearly labelled, and finish the kernel run later or after shrinking the search tree. |
| A chunk overflows the stack or memory | Duet's benchmark | Smaller chunks. More lemmas means more elaboration time, so recheck the projection. |
| `reduction` proof stalls (sorting or least-pair lemmas) | Muse status, Tue 18:00 | Prove the stuck lemma per q by `decide +kernel` over all words of Z\_q^4. Duet or Dots helps after Gate 2. |
| q=7 generated files are too large for the repository (tens of thousands of lemmas) | Dots' first q=7 generation | Never commit them. Generate at build time; commit only the generator and a sha256 of its output. |
| No machine for the q=7 run, or Actions quota too small | Dots' proposal, Tue 20:00 | Sai's own computer. A paid larger runner only with Sai's approval. |
| Agents drift apart on formats | Any build break across owners | The contract is frozen; format files are posted on Day 0; changes go through `lean/INTERFACES.md` with both other agents' acknowledgement. |
| An agent loses context at a usage limit | A stalled status file | Small commits and a status update at every checkpoint. Each new session starts by reading this plan and its own status file. |
