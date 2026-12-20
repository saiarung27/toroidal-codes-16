/-! The statement of the result. Every other file proves things about the definitions here, so a change to this file changes what is being claimed. Core Lean only. -/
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
