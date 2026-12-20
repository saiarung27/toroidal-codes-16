import Toroidal.Theory.Isometry

/-!
The format for one anchor's orbit-elimination certificate.
The generator fills this format, and `Toroidal.Peel.Check` recomputes every
mathematical fact it relies on and trusts none of the fields below.

Core Lean only.  No Mathlib, no generated-file exceptions.

## What the data means

Fix an anchor `b` (the anchor itself is an argument to `peelCheck`, not a
field, so data cannot silently switch anchors).  The checker starts from
the recomputed common neighbourhood

    A = adjMask b (zeroW q) &&& adjMask b b

and processes `PeelData.roots` in list order.  Each root removes one whole
orbit of the recomputed anchor group `stabilizer b`.  The certificate is
accepted only if every root passes at the moment it is processed and the
final `A` is `0`.

## Field-by-field contract

`PeelRoot.z`
: The representative third point of this root.  Must lie in the current `A`
  when the root is processed.

`PeelRoot.listed`
: The mask `L` for this root, as a `Nat` bit set indexed by
  `Toroidal.idx`: bit `idx x` is set exactly for the words `x` the generator
  claims are in `L`.  The chunk checker proves `NodeOK b listed 13` for this exact mask.
  The checker requires every neighbour of `z` in the current `A` to lie in
  `listed`, tested as `(A &&& adjMask b z) &&& listed = A &&& adjMask b z`.
  Core Lean has no complement operation on `Nat`, so the condition is
  written in this equivalent subset form. `listed` may contain extra
  words. That only makes the `NodeOK` fact harder to prove, and it
  never makes the peel step unsound.

`PeelRoot.orbit`
: The orbit removed by this root, as `(point, witness)` pairs.
  `point` is a word claimed to be in the current `A` and in the orbit of
  `z`.  `witness` is a `Symmetry` claimed to lie in the recomputed
  `stabilizer b` and to satisfy `applySym b witness point = z`.
  The checker additionally requires `z` itself to be listed, the points to
  be duplicate-free, and the point set to be closed under every element of
  the recomputed `stabilizer b`.  Together with the witnesses this forces
  the listed points to be exactly the orbit of `z`: witnesses give
  "no point outside the orbit", closure plus `z` gives "no orbit point
  missing".  Order inside `orbit` is free.

`PeelData.roots`
: Roots in removal order.  Order is otherwise free: any order in which
  each root's neighbours-in-current-`A` are covered by its `listed` mask
  and the final `A` is empty is accepted.  One `NodeOK b root.listed 13`
  fact is required per root, in this same list.

There are deliberately no fields for `A`, the anchor group, adjacency,
orbit sizes, counts, or thresholds.  All of those are recomputed or are
arguments of the checker/theorem.

CHECKER CHANGE, Phase 2 (flagged, 2026-12-14): this data format did
NOT change.  The checker in `Toroidal.Peel.Check` was parameterized
over a mask function `M` (`peelCheckM`), with soundness requiring a
proof `forall x, M x = adjMask b x`, so generated anchors can reuse
their proved rotation lookup instead of the slow reference `adjMask`
per root.  `peelCheck` and `anchorExcluded_of_peel` keep their
original statements as the `M := adjMask b` wrappers.  Where this file
says the checker recomputes `adjMask`, read: it uses `M`, which the
soundness hypothesis proves equal to `adjMask b` everywhere.
-/

namespace Toroidal

/-- One orbit-elimination root.  See the module documentation for the exact
meaning of every field. -/
structure PeelRoot (q : Nat) where
  /-- Representative third point; must be in the current alive set. -/
  z : Word q
  /-- Mask `L` indexed by `idx`. The chunk checker proves `NodeOK b listed 13`. -/
  listed : Nat
  /-- `(point, witness)` pairs: the full orbit of `z`, each point with a
  stabilizer element sending it to `z`. -/
  orbit : List (Word q × Symmetry)

/-- Orbit-elimination data for one anchor: roots in removal order. -/
structure PeelData (q : Nat) where
  /-- Roots in the order the checker must process them. -/
  roots : List (PeelRoot q)

end Toroidal
