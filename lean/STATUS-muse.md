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
