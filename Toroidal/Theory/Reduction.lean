import Toroidal.Theory.Normalize

/-!
The least-edge reduction: excluding every anchor excludes every code.

Day 0 status: final statement only, proof is a `sorry` skeleton.  Core Lean
only for now; the plan allows Mathlib inside this file alone if the proof
truly needs it, and that decision has not been taken.
-/

namespace Toroidal

/-- Muse's `reduction` obligation, with exactly the interface statement.
`Toroidal.Interface` keeps its stub until this proof lands, then re-exports
this theorem under the interface name. -/
theorem reduction_core (q t : Nat) [NeZero q] (ht : 0 < t)
    (h : ∀ b ∈ anchors q t, AnchorExcluded b) : ∀ c : List (Word q), ¬ IsCode c t := by
  sorry

end Toroidal
