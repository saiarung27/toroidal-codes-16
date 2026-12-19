# STATUS — Muse

## Day 0 checkpoint, 2026-12-14 17:00 EST (written early; 23:00 deadline)

Branch `lean-muse`, base `b951c6e6545e3bc5b163ea1844414925b8e574b7`.
At the start of this run `origin/lean-formal`, `origin/lean-muse`,
`origin/lean-duet`, and `origin/lean-dots` all still pointed at `b951c6e`;
`origin/main` was `c80c501f411d00467d1b255eb3dd1938e45ec6c4`. Dots' build
setup had not landed, so compilation was direct `lean` with `LEAN_PATH`
pointing at compiled `.olean` files, per the addendum. No lakefile was added.

### Done

- Read `lean/PLAN.md`, the frozen `Toroidal/Spec.lean` and
  `Toroidal/Contract.lean`, `Toroidal/Interface.lean`,
  `evidence/README.md`, `evidence/SECOND-REPLAY.md`, and
  `formal/Rules.lean`. No evidence/C++ or other repository scripts were run.
- `Toroidal/Theory/Isometry.lean` — final definitions for coordinates,
  translation, reflection, raw signed permutations with a recomputable
  validity test, the 384-element signed-permutation list (24 explicit
  orders times 16 sign choices), anchor symmetries, and the recomputed
  stabilizer. Final theorem statements for translation/reflection/signed/
  symmetry invariance of `squared`, `etype`, and `Adj`, injectivity,
  enumeration completeness/length, and common-neighbourhood preservation.
- `Toroidal/Theory/Normalize.lean` — `canonicalWord` defined; final
  statements for `sorter`, its validity and action, canonicity, distance and
  edge-type preservation, and anchor membership.
- `Toroidal/Theory/Reduction.lean` — final `reduction_core` statement,
  identical in content to the interface stub. Core Lean only so far.
- `Toroidal/Peel/Format.lean` — final format, every field documented.
  Dots can start the generator from it. One root is `z`, `listed` (the exact
  mask Duet proves `NodeOK b listed 13` for), and `orbit` as
  `(point, witness)` pairs; roots are in removal order. No fields for the
  alive set, group, adjacency, counts, or threshold.
- `Toroidal/Peel/Check.lean` — real Bool `peelCheck`, not a skeleton. It
  recomputes `A_b`, `stabilizer b`, neighbours through `adjMask`, witness
  membership and action, duplicate-freedom, orbit closure under the whole
  stabilizer, and final emptiness.
- `Toroidal/Peel/Sound.lean` — final `anchorExcluded_of_peel` statement:
  one Bool check plus one `NodeOK b r.listed 13` fact per root.
- `Toroidal/Peel/Example.lean` — `q = 3, t = 3` data for both anchors
  `(1,1,1,0)` (4 roots) and `(1,1,1,1)` (1 root). Both pass the real
  `peelCheck` by `decide +kernel`, and a planted broken copy with one orbit
  point missing is rejected by `decide +kernel`.
- `Toroidal/Interface.lean`, `Toroidal/Spec.lean`, and
  `Toroidal/Contract.lean` were not edited. No other agent's files, and no
  `evidence/`, `formal/`, C++, PDF, or paper files, were touched.

### Not proved / stub inventory

28 `sorry`s in Muse-owned files, plus the pre-existing Interface stubs.
Nothing below is proved, and no deliverable containing one is marked done
as a proof.

- `Theory/Isometry.lean` (19): `etype_sub_core`, `squared_translate`,
  `etype_translate`, `adj_translate`, `translate_injective`,
  `squared_reflect`, `etype_reflect`, `adj_reflect`, `reflect_injective`,
  `squared_applySigned`, `etype_applySigned`, `adj_applySigned`,
  `applySigned_injective`, `mem_allSignedPerms`, `allSignedPerms_length`,
  `etype_applySym`, `adj_applySym`, `applySym_injective`,
  `applySym_mem_common`.
- `Theory/Normalize.lean` (7): the body of `sorter`, `sorter_valid`,
  `applySigned_sorter`, `canonicalWord_isCanonical`,
  `squared_canonicalWord`, `etype_canonicalWord`,
  `canonicalWord_mem_anchors`.
- `Theory/Reduction.lean` (1): `reduction_core`.
- `Peel/Sound.lean` (1): `anchorExcluded_of_peel`.
- `Peel/Format.lean`, `Peel/Check.lean`, `Peel/Example.lean`: no `sorry`.

Interface naming: the theory theorems are `etype_sub_core` and
`reduction_core` while the Interface stubs exist, because a module cannot
import two declarations with the same full name. When each proof lands, the
corresponding Interface stub is replaced by the import plus the interface
name. This needs no other agent's file to change.

### Design assumptions that failed, and the fixes

1. Core Lean 4.19.0 has no `Complement Nat`, so the plan's
   `(A &&& adjMask b z &&& ~~~L) = 0` cannot be written as stated.
   `peelCheck` uses the equivalent subset test
   `(A &&& adjMask b z) &&& listed = A &&& adjMask b z`.
2. Core Lean 4.19.0 has no `List.Forall` and no `Function.Injective`.
   The soundness hypothesis is `∀ r ∈ d.roots, NodeOK b r.listed 13`, and
   injectivity is stated unfolded. Same content, core names.
3. Core Lean has no `Neg (Fin q)` for arbitrary `q`; signed coordinates use
   `(0 : Fin q) - x`.
4. Kernel cost, measured: filtering all `4^4` raw orders with a `Nodup`
   decision inside `peelCheck` made even the one-root `q = 3` example take
   27.01 s and about 2.0 GB child RSS. The 24 orders are now listed
   explicitly (completeness is `mem_allSignedPerms`, still to prove), which
   brought that example file to 3.04 s. The current Example file, with both
   anchors and the planted failure, builds in 9.15 s. This still uses
   Interface's slow reference `adjMask`, so it does not measure the final
   checker; the under-1-minute-per-anchor budget remains unproven and must
   be remeasured when Duet's fast `adjMask` lands. No q=7 generation or
   timing was started, per the Tuesday 12:00 go/no-go.

### Build

Lean 4.19.0 exactly (`leanprover/lean4:v4.19.0`, commit `6caaee842e94`).
Direct compilation, one module at a time, `LEAN_PATH` set to the `.olean`
directory, `--root=.`, in dependency order: Spec, Contract, Interface,
Theory/Isometry, Theory/Normalize, Theory/Reduction, Peel/Format,
Peel/Check, Peel/Sound, Peel/Example. All exit 0; only `sorry` warnings.

Final run: Spec 0.39 s, Contract 0.53 s, Interface 0.48 s, Isometry
1.34 s, Normalize 0.56 s, Reduction 0.36 s, Format 0.47 s, Check 0.60 s,
Sound 0.36 s, Example 9.15 s. Cumulative child peak RSS 839,536 kB,
reached at Example (the kernel `decide` checks); every other module stayed
under about 310 MB cumulative. Shared VM load was about 2.5-3.5 during the
runs, so treat seconds as indicative, not benchmark-grade.

### Blocked

- Nothing for Day 0. Dots' lake/CI setup had not landed at 17:00 EST;
  direct `lean` was used instead, as instructed.
- Final `peelCheck` kernel budget cannot be measured until Duet's fast
  `adjMask` replaces the slow reference.

### Next

Day 1 by 12:00: prove `etype_sub_core` in core Lean and the isometry
lemmas, then swap Muse's `etype_sub` Interface stub. Day 1 by 18:00:
`anchorExcluded_of_peel`, using only `adjMask_spec` from Interface.

## Day 1 12:00 checkpoint, written early 2026-12-14 17:13 EST

Branch `lean-muse`, starting from `d9660b6` (Day 0). Branch tips were
re-verified by fetch at the start of this run: `origin/lean-formal`,
`origin/lean-duet`, and `origin/lean-dots` all still at `b951c6e`,
`origin/main` at `c80c501`, `origin/lean-muse` at `d9660b6`. Dots' build
setup had not landed, so compilation stayed direct `lean` with `LEAN_PATH`,
one module at a time. No lakefile was added, nothing was merged or rebased,
and no q=7 generation was started.

### Done

- `etype_sub_core` proved in core Lean, and Muse's `etype_sub` stub in
  `Toroidal/Interface.lean` swapped for an import of
  `Toroidal.Theory.Isometry` plus the same name and statement. No circular
  import: `Isometry` imports only the frozen `Contract`; `Normalize`,
  `Reduction`, and `Peel/*` all still build downstream. Spec and Contract
  untouched; in Interface only Muse's `etype_sub` stub and its import
  changed.
- Every isometry lemma in `Toroidal/Theory/Isometry.lean` proved, no
  `sorry` left in the file: translation, reflection, signed-permutation,
  and stabilizer-symmetry invariance of `squared` / `etype` / `Adj` (as
  stated), all four injectivities, `mem_allSignedPerms`,
  `allSignedPerms_length` (384), and `applySym_mem_common`.
- Method, for the record: `Fin` addition/subtraction are reduced to plain
  `Nat` case splits (no wrap, or wrap by exactly `q`) and the circular
  distance arithmetic is done on naturals by `omega`; the explicit 24
  orders are proved complete by a kernel decision over `4^4` tuples;
  `sortDesc` reordering rests on one lemma, that `insDesc` insertions
  commute. No lemma statement turned out false and no statement was
  weakened.
- Axiom audit (`#print axioms`) on `etype_sub` and all 19 Isometry
  theorems: only subsets of `[propext, Classical.choice, Quot.sound]`;
  no `sorryAx`, no `Lean.ofReduceBool`. No `admit`, new axioms,
  `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, `partial`, and
  no raised `maxHeartbeats` / `maxRecDepth`, so no `lean/timings.csv` entry
  is owed for this file.

### Build

Lean 4.19.0 exactly, clean `.olean` directory, direct `lean --root=.` with
`LEAN_PATH`, dependency order. All exit 0; the only warnings are the
remaining `sorry`s listed below.

Spec 0.53 s, Contract 0.49 s, Isometry 43.00 s, Interface 0.46 s,
Normalize 0.60 s, Reduction 0.54 s, Peel/Format 0.56 s, Peel/Check
0.93 s, Peel/Sound 0.49 s, Peel/Example 18.67 s (regression: both q=3
anchors still pass `peelCheck` by `decide +kernel`, planted broken copy
still rejected). Cumulative child peak RSS 1,009,560 kB, reached at
Isometry (the `omega` coordinate arithmetic and the 24-case symmetry
proofs); shared VM load was about 3.1-3.5, so seconds are indicative, not
benchmark-grade. Isometry's 43 s is proof-script time, not certificate
kernel time, and does not touch the per-anchor checker budget.

### Not proved / stub inventory

9 `sorry`s in Muse-owned files, plus 2 in Interface.

- `Theory/Normalize.lean` (7): the body of `sorter`, `sorter_valid`,
  `applySigned_sorter`, `canonicalWord_isCanonical`,
  `squared_canonicalWord`, `etype_canonicalWord`,
  `canonicalWord_mem_anchors`.
- `Theory/Reduction.lean` (1): `reduction_core`.
- `Peel/Sound.lean` (1): `anchorExcluded_of_peel`.
- `Interface.lean` (2): Muse's `reduction` (Day 2) and Duet's
  `adjMask_spec`. `etype_sub` is no longer a stub.

### Blocked

- Nothing for this deliverable. Final `peelCheck` kernel budget still
  cannot be measured until Duet's fast `adjMask` replaces the slow
  reference, and q=7 stays gated on the Tuesday 12:00 go/no-go.

### Next

Day 1 by 18:00: `anchorExcluded_of_peel`, using only `adjMask_spec` from
Interface. Day 2 by 12:00: Normalize and `reduction`, no Muse stub left.

## Day 1 18:00 checkpoint, written early 2026-12-14 17:20 EST

Branch `lean-muse`, starting from `1117bec`. Branch tips were re-verified
by fetch at the start of this run: `origin/lean-formal`,
`origin/lean-duet`, and `origin/lean-dots` all still at `b951c6e`,
`origin/main` at `c80c501`, `origin/lean-muse` at `1117bec`. Dots' build
setup had not landed, so compilation stayed direct `lean` with `LEAN_PATH`,
one module at a time. No lakefile, no merge or rebase, no q=7 generation.

### Done

- `anchorExcluded_of_peel` proved in `Toroidal/Peel/Sound.lean`, core Lean
  only, no `sorry` in the file. Shape unchanged: one `peelCheck b d = true`
  plus one `NodeOK b r.listed 13` fact per root. Adjacency-mask facts come
  only from `adjMask_spec`; the body of `adjMask` is never unfolded.
- Proof, for the record: induction over the roots generalising the alive
  mask, carrying the invariant that the alive mask is preserved by every
  recomputed stabilizer symmetry. The initial common neighbourhood has it
  by `applySym_mem_common`. Orbit removal preserves it without group
  inverses: a duplicate-free orbit closed under an injective symmetry
  admits no outside point mapping into it, by a pigeonhole count (adapted
  from the abstract argument in `formal/Rules.lean`). A clique meeting the
  removed orbit is sent by the checked witness to a clique through `z`
  inside the current alive mask; its other points are neighbours of `z`,
  hence in `listed`, and `NodeOK b listed 13` bounds them. A clique
  avoiding the orbit passes to the remaining roots. Also proved en route:
  `idx` is injective, and exact mask membership after `removeWords`.
- Two checker implementation changes in `Toroidal/Peel/Check.lean`, no
  format change and no change to what is recomputed: (1) `clearBit` is
  conditional xor instead of conditional subtraction, so every other bit
  is visibly unchanged; (2) witness membership in `G` is
  `G.any (fun g => decide (g = pw.2))` instead of `G.contains pw.2`,
  because core Lean has no `LawfulBEq Symmetry` instance, so `contains`
  could not be turned into list membership in the proof. The q=3
  regression below re-checks both anchors and the planted broken copy
  against the changed checker.
- Axiom audit, exact: `anchorExcluded_of_peel` depends on
  `[propext, sorryAx, Classical.choice, Quot.sound]`. The `sorryAx` comes
  through Duet's still-stubbed `adjMask_spec`
  (`[propext, sorryAx]`), the only Interface theorem the proof invokes;
  there is no Muse `sorry` in `Peel/Sound.lean` or `Peel/Check.lean`.
  This theorem is therefore not clean until Duet's `adjMask_spec` lands,
  and the audit must be rerun then. No `admit`, new axioms,
  `native_decide`, `Lean.ofReduceBool`, `implemented_by`, `@[extern]`,
  `unsafe`, `partial`, and no raised `maxHeartbeats` / `maxRecDepth`.

### Build

Lean 4.19.0 exactly, clean `.olean` directory, direct `lean --root=.` with
`LEAN_PATH`, dependency order, one module at a time. All exit 0; the only
warnings are the remaining `sorry`s below. (A first clean-rebuild attempt
was cut off by a VM restart and was rerun from scratch; these are the
rerun's numbers.)

Spec 4.41 s, Contract 0.75 s, Isometry 33.71 s, Interface 0.32 s,
Normalize 0.25 s, Reduction 0.21 s, Peel/Format 0.26 s, Peel/Check
0.40 s, Peel/Sound 1.72 s, Peel/Example 9.66 s (regression: both q=3
anchors pass the changed `peelCheck` by `decide +kernel`, planted broken
copy rejected). Cumulative child peak RSS 1,103,424 kB, reached at
Isometry; shared VM load was about 3.5 at the start and 2.9 at the end,
just after a restart, so seconds are indicative, not benchmark-grade.
The under-1-minute-per-anchor checker budget is still unmeasured: q=3
with the slow reference `adjMask` does not measure it.

### Not proved / stub inventory

8 `sorry`s in Muse-owned files, plus 2 in Interface.

- `Theory/Normalize.lean` (7): the body of `sorter`, `sorter_valid`,
  `applySigned_sorter`, `canonicalWord_isCanonical`,
  `squared_canonicalWord`, `etype_canonicalWord`,
  `canonicalWord_mem_anchors`.
- `Theory/Reduction.lean` (1): `reduction_core`.
- `Peel/Format.lean`, `Peel/Check.lean`, `Peel/Sound.lean`,
  `Peel/Example.lean`: no `sorry`.
- `Interface.lean` (2): Muse's `reduction` (Day 2) and Duet's
  `adjMask_spec`, on which `anchorExcluded_of_peel`'s `sorryAx` depends.

### Blocked

- Nothing for this deliverable. Final `peelCheck` kernel budget and a
  clean axiom audit both wait on Duet's fast `adjMask` and proved
  `adjMask_spec`; q=3 end-to-end `AnchorExcluded` waits on Duet's real
  `NodeOK` facts. q=7 stays gated on the Tuesday 12:00 go/no-go.

### Next

Day 2 by 12:00: Normalize and `reduction`, no Muse stub left in
Interface.

## Day 2 12:00 checkpoint, written early 2026-12-14 17:30 EST

Branch `lean-muse`, starting from `95c82af`. Branch tips re-verified by
fetch at the start of this run: `origin/lean-formal`, `origin/lean-duet`,
and `origin/lean-dots` all still at `b951c6e`, `origin/main` at `c80c501`,
`origin/lean-muse` at `95c82af`. Dots' build setup had not landed, so
compilation stayed direct `lean` with `LEAN_PATH`, one module at a time.
No lakefile, no merge or rebase, no q=7 generation.

### Done

- Normalize proved in core Lean, all 7 items, no `sorry`. `sorter` is
  constructed, not chosen: the same insertion sort `sortDesc` runs on
  magnitudes is run on coordinate indices keyed by those magnitudes, so
  sorted indices and sorted magnitudes agree by construction; signs fold
  each coordinate to its magnitude. `sorter_valid`, `applySigned_sorter`,
  `canonicalWord_isCanonical`, `squared_canonicalWord`,
  `etype_canonicalWord`, and `canonicalWord_mem_anchors` all proved.
- `reduction_core` proved in core Lean; Mathlib was not needed. Proof: a
  16-word code has a least ordered edge under the `atLeast` edge-type order
  (total and transitive, so a nonempty list has a least element);
  translating one endpoint to zero and applying the sorter sends that edge
  to `0` and a canonical anchor, preserves every edge type, and sends the
  other fourteen words to a 14-clique in the common neighbourhood, which
  `AnchorExcluded` forbids. The `0 < t` hypothesis is genuinely unused.
- Muse's `reduction` stub in `Toroidal/Interface.lean` swapped for an
  import of `Toroidal.Theory.Reduction` plus the same name and statement.
  No circular import: Reduction imports Normalize imports Isometry imports
  the frozen Contract; Peel/* rebuild downstream of Interface. No Muse
  stub remains anywhere.
- Per-root facts as one nested conjunction, at Sai's request. Core Lean
  4.19.0 has no `List.Forall` (that name is Mathlib-only), so Muse-owned
  `Toroidal/Util/ListForall.lean` (core Lean, imports nothing but `Init`,
  committed first on its own as `6706b60` so Duet can pick it up early)
  defines `Toroidal.ListForall` as a recursive nested conjunction, with
  `listForall_iff : ListForall p l ↔ ∀ x ∈ l, p x`.
  `Toroidal/Peel/Sound.lean` imports it and adds the one-line
  `nodeOK_of_forall` turning
  `ListForall (fun r => NodeOK b r.listed 13) d.roots` into the
  `∀ r ∈ d.roots, NodeOK b r.listed 13` form `anchorExcluded_of_peel`
  takes. For roots `[r₁, r₂]` it is definitionally
  `NodeOK b r₁.listed 13 ∧ NodeOK b r₂.listed 13 ∧ True`. Duet imports
  the same Util file. A compile-time usage check in the Util file supplies
  a plain nested conjunction.
- Three already-proved Isometry helpers (`sub_val_cases`, `word_ext`,
  `applySigned_zero`) were un-`private`d in Muse-owned
  `Theory/Isometry.lean` rather than duplicated. No statement changed.
- Design failure found by the clean rebuild, fixed: Reduction's private
  `rel_or_of_pairwise` / `nodup_map_inj` / `mag_comm` collided in the
  kernel with Peel/Sound's same-named privates
  (`Toroidal.rel_or_of_pairwise._proof_1` already declared) once Interface
  imported Reduction upstream of Peel. Reduction's copies are renamed
  `pairwise_rel_or`, `nodup_map_injective`, `mag_commutative`.
- Axiom audit, exact: `reduction` `[propext, Classical.choice,
  Quot.sound]` — clean, it does not use Duet's stub; `etype_sub`,
  `sorter_valid`, `applySigned_sorter`, `canonicalWord_isCanonical`,
  `squared_canonicalWord`, `canonicalWord_mem_anchors` each
  `[propext, Quot.sound]`; `etype_canonicalWord`
  `[propext, Classical.choice, Quot.sound]`; `nodeOK_of_forall` and
  `listForall_iff` `[propext, Quot.sound]`. `anchorExcluded_of_peel` remains
  `[propext, sorryAx, Classical.choice, Quot.sound]`, the `sorryAx` only
  through Duet's still-stubbed `adjMask_spec`; rerun when that lands.
  No `admit`, new axioms, `native_decide`, `Lean.ofReduceBool`,
  `implemented_by`, `@[extern]`, `unsafe`, `partial`, and no raised
  `maxHeartbeats` / `maxRecDepth`.

### Build

Lean 4.19.0 exactly, clean `.olean` directory, direct `lean --root=.` with
`LEAN_PATH`, dependency order, one module at a time. All exit 0; the only
warning in the whole tree is Duet's `adjMask_spec` sorry.

Spec 0.27 s, Contract 0.39 s, Isometry 28.88 s, Normalize 2.34 s,
Reduction 2.83 s, Interface 0.24 s, Peel/Format 0.25 s, Peel/Check
0.45 s, Peel/Sound 1.63 s, Peel/Example 9.53 s (regression: both q=3
anchors pass `peelCheck` by `decide +kernel`, planted broken copy
rejected). Cumulative child peak RSS 971,168 kB, reached at Isometry;
shared VM load about 2.2, so seconds are indicative, not benchmark-grade.
The under-1-minute-per-anchor checker budget is still unmeasured: q=3
with the slow reference `adjMask` does not measure it.

### Not proved / stub inventory

Zero `sorry`s in Muse-owned files. One in Interface: Duet's
`adjMask_spec`, on which `anchorExcluded_of_peel`'s `sorryAx` depends.

### Blocked

- Nothing in Muse's lane. A clean `anchorExcluded_of_peel` axiom audit,
  the final `peelCheck` kernel budget, and q=3 end-to-end
  `AnchorExcluded` all wait on Duet's fast `adjMask`, proved
  `adjMask_spec`, and real `NodeOK` facts. q=7 stays gated on the Tuesday
  12:00 go/no-go.

### Next

Day 2 12:00-20:00 integration support: fix any failure in Muse files
within the hour, rerun the axiom audit when `adjMask_spec` lands.

## Takeover Phase 1 · 2026-12-14 evening EST

By Sai's order Muse took up Duet+Dots. See STATUS-duet.md and
STATUS-dots.md takeover sections. Headline: checker soundness proved,
`anchorExcluded_of_peel` axioms now clean, zero sorries anywhere, packed
table measured winner, q8 `tableCheck` cost is the blocker before q8
generation. $0 compute route only. Local diff only, parent review before
any commit.

## Phase 2 peel parameterization + q3-6 · 2026-12-14 night EST

CHECKER CHANGE, flagged in Peel/Format, Check and Sound: the peel
checker is parameterized over `M : Word q -> Nat` (`peelCheckM`), with
soundness requiring `forall x, M x = adjMask b x` (exactly
`LookupCorrect` for a rotation lookup).  The data format did not
change.  `peelCheck` and `anchorExcluded_of_peel` keep their original
statements, unweakened, as `M := adjMask b` wrappers; internal
`peelRootCheck`/`peelRootsCheck` gained `M`.  Added
`anchorExcluded_of_peelRun` (proved `M`, proved group literal `G`,
run chained from per-root decides) and `peelRootsCheck_cons`, because
measurement forced it: q6 anchor 720 peel in one decide peaked
5.6 GB (literal group and Bool-equality shapes alike -- not the
stabilizer, not `decide` equality), full file OOM-killed; one decide
per root peaked 2.3 GB.  Peel Example regression green (both q3
anchors pass, planted broken rejected) in the clean build.

`maxMin3/4/5/6` proved; axioms each exactly
`[propext, Classical.choice, Quot.sound]`, same for
`anchorExcluded_of_peel` and `anchorExcluded_of_peelRun`.  Clean build
69 modules 546.5 s wall summed, peak 3.7 GB (q6 A756, G=128); details
in STATUS-dots.md / timings.csv.  Uncommitted for parent review.
No q7; q8 generation awaits the parent decision, with peel (2.21M
closure units vs q6 0.39M) and the unmeasured real-chunk rotation
A/B as the two open costs.

## Phase 3 q = 8 · 2026-12-14 night EST

`Toroidal.maxMin8 : MaxMinIs 8 19` proved; see STATUS-dots.md and the
optimization log for the A/B, layout, counts and clean-build numbers.
Peel stayed the memory ceiling: A2304 has single 131,072-closure-unit
roots at 3,465,472 KiB that no file split can shrink; capped peel
groups otherwise stayed near or under about 1.9 GB.  No checker or
theory change this phase; generator, Main and CI only.  Axioms for
maxMin3/4/5/6/8 each exactly `[propext, Classical.choice,
Quot.sound]`.  Uncommitted for parent review.  No q = 7 generation or
sample (no zstd on this VM); Tuesday 12:00 go/no-go stands.

## q = 7 preparation · 2026-12-15 morning EST

Claude verified q = 8 independently; lean-formal dbdac8d.  This diff
prepares q = 7 and does NOT start the full run.  CI is workflow_dispatch
plus PRs into lean-formal only.  `maxMin7` is in Toroidal/Main7.lean,
unimported by Toroidal.lean; Lake 4.19's default glob is Glob.one, so
the default target is unchanged at 473 modules (proved by replica with
poisoned Main7/Q7 and by import-closure diff).  The checker/Peel test
and example modules were never in the CI target.

Certificate restored (sha256 df30ff3a...5f7d).  The generator streams
split anchors root by root into a staging tree, installed only after
counts check; q = 3..6 and 8 regenerate byte-identical to their
recorded sha256s.  Packed tables pad to a power of two (q = 7: 2401 to
4096 entries).  Full q = 7 generation: 18 anchors, 1,040 roots,
3,990,476 nodes, 341,758,564 placements, 6,407 third points, 19,361
files, 1,856,467,200 bytes, sha256
ea742bb0cb05b4f0a1b4bf3aeca813347e3de1a1f67527fe10c89af8244a3a08,
1,026.8 s wall / 822.5 s CPU / 4,384,444 KiB peak on the shared VM.
Tree and index gitignored.

Pilot anchor 1135 (3,2,1,1), the smallest with real chunk work
(55,236 placements, 217 roots; smaller nonempty anchors are at most
5,507 placements and measure only overhead), built end to end:
102.2 CPU s rotation, peak 1,592,928 KiB.  Same anchor forced hybrid:
chunks 29.2 CPU s against 58.0 rotation.  Real generated A1127 Base
19.0 CPU s and C0 (19,266 tokens, 18,884 placements) 7.224 CPU s,
870,500 KiB; its kernel replay 6.4 CPU s.  Per-module rows in
lean/timings.csv.

Projection, labelled: chunks about 36-45 CPU-hours to build (349.9M
tokens at the measured big-chunk rate, plus dependency loading the
sample does not carry) and about 32 CPU-hours to replay; peel, bases,
assemblies and index are small beside that.  Build alone is under
Sai's 60 CPU-hour threshold; build plus replay, about 70-80
CPU-hours, is OVER it.  Disk is not: source 1.9 GB (5.4 MB per million
placements), oleans about 3 GB, transient staging about 2x source.
Recommended machine: 16 cores, 48 GB RAM (about 2.5 GB budgeted per
job plus headroom; generation alone peaked 4.4 GB), 25 GB free disk.
Chunk-group chain depth is 9 on A799, so 16 jobs have real width.

tools/gen/build.py has --jobs N (DAG scheduler, resumable, 12 tests).
tools/q7/run.sh --jobs N is the one fresh-machine command: elan Lean
4.19.0, restore, generate-or-matching-sha256, build, axioms, parallel
kernel replay (tools/q7/Replay.lean, own declarations only; planted
ill-typed olean rejected in tools/q7/test_replay.py), logged to
lean/q7-run-<date>.log, rerun-safe.  NOT proved: the full q = 7 build
has not run, Main7 has not been built against the real tree, and no
machine is named yet.
