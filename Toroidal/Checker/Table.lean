import Toroidal.Interface
/-!
# Adjacency tables (owner: Duet)

An `AdjTable` is a balanced binary search tree from word indices to adjacency masks. A
generator writes one literal table per anchor `b`; `Correct b tbl` says every word's entry is
`adjMask b x`, and is closed once per anchor by `decide +kernel`.
-/
namespace Toroidal.Checker

/-- Binary search tree keyed by word index. -/
inductive AdjTable where
  | nil
  | node (l : AdjTable) (key mask : Nat) (r : AdjTable)

namespace AdjTable

/-- Mask stored under `x`, or `0` if absent. Written with the recursor and the kernel-accelerated
`Nat.blt`/`Nat.beq` so that the kernel walks one level per comparison. -/
noncomputable def find (t : AdjTable) : Nat → Nat :=
  AdjTable.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ key mask _ fl fr x =>
      Bool.rec (Bool.rec (fr x) mask (Nat.beq x key)) (fl x) (Nat.blt x key)) t

/-- Every word's entry is its adjacency mask under `b`. -/
def Correct {q : Nat} [NeZero q] (b : Word q) (tbl : AdjTable) : Prop :=
  ∀ x : Word q, tbl.find (idx x) = adjMask b x

end AdjTable
end Toroidal.Checker
