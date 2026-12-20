import Init

/-!
A predicate holding for every entry of a list, as one nested conjunction.

Core Lean 4.19.0 has no `List.Forall` (that name is Mathlib-only), so this
file defines the core-only replacement shared by Peel and the checker.
It imports nothing but `Init`.

For `[r₁, r₂]`, `ListForall p [r₁, r₂]` is definitionally
`p r₁ ∧ p r₂ ∧ True`, so generated code can supply one nested conjunction
of per-entry facts directly.
-/

namespace Toroidal

/-- `p` holds for every entry, as a recursive nested conjunction. -/
def ListForall {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | a :: l => p a ∧ ListForall p l

theorem listForall_iff {α : Type} {p : α → Prop} {l : List α} :
    ListForall p l ↔ ∀ x ∈ l, p x := by
  induction l with
  | nil => simp [ListForall]
  | cons a l ih =>
      constructor
      · intro h x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h.1
        · exact ih.mp h.2 x hx
      · intro h
        exact ⟨h a (by simp), ih.mpr (fun x hx => h x (by simp [hx]))⟩

/-- Compile-time usage check: a plain nested conjunction is accepted. -/
private theorem listForall_usage_check : ∀ x ∈ [1, 2], x < 3 :=
  (listForall_iff (p := fun x => x < 3) (l := [1, 2])).mp ⟨by omega, by omega, trivial⟩

end Toroidal
