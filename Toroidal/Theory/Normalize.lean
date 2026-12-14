import Toroidal.Theory.Isometry

/-!
Normalising a difference word to its canonical anchor.

Core Lean only.  Day 0 status: `canonicalWord` is defined; `sorter` and all
theorem proofs are `sorry` skeletons.  Nothing here is proved yet.
-/

namespace Toroidal

/-- A magnitude, read back as a residue.  Magnitudes of residues are below
`q`, so the `% q` in this definition is only there to give core Lean the
`Fin q` bound without a proof field; `canonicalWord` theorems must discharge
it. -/
def magFin {q : Nat} [NeZero q] (m : Nat) : Fin q :=
  ⟨m % q, Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne q))⟩

/-- The canonical word of `d`: the decreasing list of the magnitudes of its
coordinates, read as a word.  The list from `sortDesc` always has four
entries; the fallback branches exist only to make the definition total in
core Lean and must be shown unreachable in the theorems below. -/
def canonicalWord {q : Nat} [NeZero q] (d : Word q) : Word q :=
  match sortDesc [mag 0 d.1, mag 0 d.2.1, mag 0 d.2.2.1, mag 0 d.2.2.2] with
  | [a, b, c, e] => (magFin a, magFin b, magFin c, magFin e)
  | _ => zeroW q

/-- A signed permutation taking `d` to `canonicalWord d`.
Day 0 skeleton: the body is a `sorry`, not a construction. -/
def sorter {q : Nat} [NeZero q] (d : Word q) : SignedPerm := by
  sorry

theorem sorter_valid {q : Nat} [NeZero q] (d : Word q) :
    (sorter d).valid = true := by
  sorry

theorem applySigned_sorter {q : Nat} [NeZero q] (d : Word q) :
    applySigned (sorter d) d = canonicalWord d := by
  sorry

theorem canonicalWord_isCanonical {q : Nat} [NeZero q] (d : Word q) :
    isCanonical (canonicalWord d) = true := by
  sorry

theorem squared_canonicalWord {q : Nat} [NeZero q] (d : Word q) :
    squared (zeroW q) (canonicalWord d) = squared (zeroW q) d := by
  sorry

theorem etype_canonicalWord {q : Nat} [NeZero q] (d : Word q) :
    etype (zeroW q) (canonicalWord d) = etype (zeroW q) d := by
  sorry

/-- A canonical word at squared distance at least `t` from zero is an anchor.
Stated for `canonicalWord d` so the reduction can apply it directly to a
normalised least edge. -/
theorem canonicalWord_mem_anchors {q t : Nat} [NeZero q] {d : Word q}
    (hd : t ≤ squared (zeroW q) d) : canonicalWord d ∈ anchors q t := by
  sorry

end Toroidal
