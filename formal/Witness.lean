import Std

namespace Torus
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

abbrev Word (q : Nat) := Fin q × Fin q × Fin q × Fin q

def term {q : Nat} (x y : Fin q) : Nat :=
  let a := x.val - y.val + (y.val - x.val)
  let b := min a (q - a)
  b*b

def squared {q : Nat} (x y : Word q) :=
  term x.1 y.1 + term x.2.1 y.2.1 + term x.2.2.1 y.2.2.1 + term x.2.2.2 y.2.2.2

def Attains {q : Nat} (c : List (Word q)) (d : Nat) : Prop :=
  c.length = 16 ∧ c.Nodup ∧ c.Pairwise (fun x y => d ≤ squared x y) ∧
  ∃ x ∈ c, ∃ y ∈ c, x ≠ y ∧ squared x y = d

theorem symmetric {q : Nat} (x y : Word q) : squared x y = squared y x := by
  have h (a b : Fin q) : term a b = term b a := by
    unfold term
    rw [Nat.add_comm (a.val - b.val)]
  unfold squared
  rw [h x.1, h x.2.1, h x.2.2.1, h x.2.2.2]

def c7 : List (Word 7) := [
  (0, 0, 0, 0),
  (2, 2, 2, 0),
  (4, 3, 6, 3),
  (3, 0, 3, 4),
  (6, 6, 2, 3),
  (1, 5, 6, 4),
  (5, 4, 5, 0),
  (2, 4, 2, 3),
  (5, 2, 3, 2),
  (0, 2, 5, 5),
  (3, 0, 0, 2),
  (4, 1, 6, 6),
  (3, 5, 1, 6),
  (2, 6, 4, 1),
  (6, 3, 1, 6),
  (1, 3, 6, 1)]
theorem lower7 : Attains c7 12 := by
  refine ⟨rfl, ?_, ?_, (0,0,0,0), ?_, (2,2,2,0), ?_, ?_, ?_⟩
  all_goals decide +kernel
#print axioms lower7

def c8 : List (Word 8) := [
  (0, 0, 0, 0),
  (4, 1, 1, 1),
  (5, 3, 7, 5),
  (1, 2, 6, 4),
  (4, 4, 3, 4),
  (0, 6, 5, 5),
  (4, 7, 6, 6),
  (0, 3, 2, 3),
  (6, 4, 6, 1),
  (2, 3, 5, 0),
  (1, 4, 1, 7),
  (3, 0, 2, 5),
  (7, 7, 1, 4),
  (5, 0, 5, 2),
  (1, 7, 4, 1),
  (5, 5, 2, 0)]
theorem lower8 : Attains c8 19 := by
  refine ⟨rfl, ?_, ?_, (0,0,0,0), ?_, (4,1,1,1), ?_, ?_, ?_⟩
  all_goals decide +kernel
#print axioms lower8

end Torus
