import Toroidal.Contract
import Toroidal.Theory.Isometry
import Toroidal.Theory.Reduction
import Toroidal.Checker.Adj
/-! The two theory results the rest of the proof builds on, re-exported under short names. `etype_sub` says edge types do not change under translation. `reduction` says that excluding every anchor excludes every code. The adjacency table `Toroidal.adjMask` and its correctness statement live in `Toroidal/Checker/Adj.lean`. -/
namespace Toroidal

/-- Edge types are translation invariant. -/
theorem etype_sub {q : Nat} [NeZero q] (x y : Word q) :
    etype x y = etype (zeroW q) (subW y x) :=
  etype_sub_core x y

/-- Excluding every anchor excludes every code. -/
theorem reduction (q t : Nat) [NeZero q] (ht : 0 < t)
    (h : ∀ b ∈ anchors q t, AnchorExcluded b) : ∀ c : List (Word q), ¬ IsCode c t :=
  reduction_core q t ht h

end Toroidal
