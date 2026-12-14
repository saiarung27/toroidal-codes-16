import Toroidal.Interface
import Toroidal.Peel.Format

/-!
The orbit-elimination checker.  Core Lean only.

This is a real Bool checker, not a skeleton: it recomputes the alive set,
the anchor group, adjacency (through `adjMask`), orbit membership,
witnesses, closure, and final emptiness.  Its soundness theorem is in
`Toroidal.Peel.Sound` and is still a `sorry` skeleton on Day 0, so a `true`
result here is not yet a proved `AnchorExcluded`.

Kernel-cost note: `stabilizer b` is computed once per `peelCheck` call and
threaded through the roots.  `adjMask` is still Interface's slow reference
until Duet's fast version lands; timings taken before then do not measure
the final checker.
-/

namespace Toroidal

/-- Boolean mask membership, indexed by `idx`. -/
def inMaskB {q : Nat} (m : Nat) (x : Word q) : Bool := m.testBit (idx x)

/-- Clear one bit.  Conditional, so clearing an absent bit is a no-op rather
than a borrowing subtraction. -/
def clearBit (m i : Nat) : Nat := if m.testBit i then m - (1 <<< i) else m

/-- Remove every listed word from a mask. -/
def removeWords {q : Nat} (m : Nat) (xs : List (Word q)) : Nat :=
  xs.foldl (fun acc x => clearBit acc (idx x)) m

/-- Check one root against the current alive mask `A` and the recomputed
anchor group `G`, returning the new alive mask on success.

Checks, in order: `z` is alive; every neighbour of `z` in `A` lies in
`listed` (subset form, since core Lean has no `Complement Nat`); `z` is in
the listed orbit; orbit points are duplicate-free; every orbit point is
alive and its witness is in `G` and sends the point to `z`; the orbit is
closed under every element of `G`. -/
def peelRootCheck {q : Nat} [NeZero q] (b : Word q) (G : List Symmetry)
    (A : Nat) (r : PeelRoot q) : Option Nat :=
  let points := r.orbit.map Prod.fst
  let neighbours := A &&& adjMask b r.z
  if inMaskB A r.z
      && neighbours &&& r.listed == neighbours
      && points.contains r.z
      && decide points.Nodup
      && r.orbit.all (fun pw =>
          inMaskB A pw.1 && G.contains pw.2 && applySym b pw.2 pw.1 == r.z)
      && G.all (fun g => points.all (fun x => points.contains (applySym b g x)))
  then some (removeWords A points)
  else none

/-- Process roots in order, threading the alive mask. -/
def peelRootsCheck {q : Nat} [NeZero q] (b : Word q) (G : List Symmetry) :
    Nat → List (PeelRoot q) → Option Nat
  | A, [] => some A
  | A, r :: rs =>
      match peelRootCheck b G A r with
      | none => none
      | some A' => peelRootsCheck b G A' rs

/--
Check one anchor's orbit-elimination data.

Recomputes `A_b = adjMask b (zeroW q) &&& adjMask b b` and
`G_b = stabilizer b` (all 384 signed permutations filtered to those fixing
`b`, each with and without reflection), processes the roots in data order,
and accepts exactly when the final alive mask is `0`.
-/
def peelCheck {q : Nat} [NeZero q] (b : Word q) (d : PeelData q) : Bool :=
  peelRootsCheck b (stabilizer b) (adjMask b (zeroW q) &&& adjMask b b) d.roots == some 0

end Toroidal
