import Toroidal.Interface
import Toroidal.Peel.Format

/-!
The orbit-elimination checker.  Core Lean only.

This is a real Bool checker, not a skeleton: it recomputes the alive set,
the anchor group, orbit membership, witnesses, closure, and final
emptiness.  Its soundness theorem is in `Toroidal.Peel.Sound`.

CHECKER CHANGE, Phase 2 (flagged, 2026-12-14): the checker is
parameterized over an adjacency-mask function `M : Word q -> Nat`
(`peelCheckM`), so a generated anchor can supply its already-proved
rotation lookup instead of recomputing the slow reference `adjMask`
once per root plus twice for the initial alive set.  The certificate
DATA format (`PeelData`/`PeelRoot`) is unchanged, `M` is never trusted
(soundness requires a proof `forall x, M x = adjMask b x`), and the
original `peelCheck` remains below with its original statement and
meaning as the `M := adjMask b` wrapper.  Only the internal
`peelRootCheck`/`peelRootsCheck` gained the `M` argument.

Kernel-cost note: `stabilizer b` is computed once per check call and
threaded through the roots.  Measured Phase 2: one `decide +kernel`
over a whole anchor is the memory problem, not the group -- q = 6
anchor 720 (41 roots) peel alone peaked at 5.6 GB in one decide and
the full anchor file was OOM-killed, with a literal group and with
Bool equality shapes alike; the same roots as one decide per root
peaked at 2.3 GB.  Generated anchors therefore prove one
`peelRootCheck` step per root against a checked group literal and
chain them with `peelRootsCheck_cons` (`anchorExcluded_of_peelRun`);
the whole-anchor Bool checks below stay for small and empty anchors.
-/

namespace Toroidal

/-- Boolean mask membership, indexed by `idx`. -/
def inMaskB {q : Nat} (m : Nat) (x : Word q) : Bool := m.testBit (idx x)

/-- Clear one bit.  Conditional xor, so clearing an absent bit is a no-op and
every other bit is visibly unchanged. -/
def clearBit (m i : Nat) : Nat := if m.testBit i then m ^^^ (1 <<< i) else m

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
def peelRootCheck {q : Nat} [NeZero q] (M : Word q → Nat) (b : Word q)
    (G : List Symmetry) (A : Nat) (r : PeelRoot q) : Option Nat :=
  let points := r.orbit.map Prod.fst
  let neighbours := A &&& M r.z
  if inMaskB A r.z
      && neighbours &&& r.listed == neighbours
      && points.contains r.z
      && decide points.Nodup
      && r.orbit.all (fun pw =>
          inMaskB A pw.1 && G.any (fun g => decide (g = pw.2)) && applySym b pw.2 pw.1 == r.z)
      && G.all (fun g => points.all (fun x => points.contains (applySym b g x)))
  then some (removeWords A points)
  else none

/-- Process roots in order, threading the alive mask. -/
def peelRootsCheck {q : Nat} [NeZero q] (M : Word q → Nat) (b : Word q)
    (G : List Symmetry) : Nat → List (PeelRoot q) → Option Nat
  | A, [] => some A
  | A, r :: rs =>
      match peelRootCheck M b G A r with
      | none => none
      | some A' => peelRootsCheck M b G A' rs

/-- One checked root, then the rest: what lets a generated anchor
decide its roots one at a time instead of in a single kernel
reduction whose cache grows with every root. -/
theorem peelRootsCheck_cons {q : Nat} [NeZero q] {M : Word q → Nat}
    {b : Word q} {G : List Symmetry} {A A' : Nat} {r : PeelRoot q}
    {rs : List (PeelRoot q)} (h : peelRootCheck M b G A r = some A') :
    peelRootsCheck M b G A (r :: rs) = peelRootsCheck M b G A' rs := by
  simp [peelRootsCheck, h]

/--
Check one anchor's orbit-elimination data, with adjacency masks supplied
by `M`.

`M` is not trusted: `anchorExcluded_of_peelM` requires a proof that
`M x = adjMask b x` for every word `x` (a proved rotation lookup
`fun x => find (idx x)` meets this through `LookupCorrect`).  The
initial alive set is `M (zeroW q) &&& M b`; `G_b = stabilizer b` (all
384 signed permutations filtered to those fixing `b`, each with and
without reflection) is still recomputed here.  Roots are processed in
data order, and the check accepts exactly when the final alive mask
is `0`.
-/
def peelCheckM {q : Nat} [NeZero q] (M : Word q → Nat) (b : Word q)
    (d : PeelData q) : Bool :=
  peelRootsCheck M b (stabilizer b) (M (zeroW q) &&& M b) d.roots == some 0

/--
Check one anchor's orbit-elimination data.

The original checker, unchanged in statement and meaning: `peelCheckM`
with the slow reference `adjMask b`, so it recomputes
`A_b = adjMask b (zeroW q) &&& adjMask b b` and every root's adjacency
mask directly.
-/
def peelCheck {q : Nat} [NeZero q] (b : Word q) (d : PeelData q) : Bool :=
  peelCheckM (adjMask b) b d

end Toroidal
