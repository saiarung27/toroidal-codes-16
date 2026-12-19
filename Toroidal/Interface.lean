import Toroidal.Contract
import Toroidal.Theory.Isometry
import Toroidal.Theory.Reduction
import Toroidal.Checker.Adj
/-! Cross-agent interface. Starts as stubs. When an owner's real theorem lands, the owner
replaces its stub here by `import` of the real module (same name, same statement).

All three stubs have landed: `etype_sub` and `reduction` below re-export
Muse's theory, and `Toroidal.adjMask` / `Toroidal.adjMask_spec` live in
`Toroidal/Checker/Adj.lean` (same names, same statements, the reference
body kept; see that file for the performance note). -/
namespace Toroidal

/-- Owner: Muse. Due Day 1, 12:00. Edge types are translation invariant. Core Lean only. -/
theorem etype_sub {q : Nat} [NeZero q] (x y : Word q) :
    etype x y = etype (zeroW q) (subW y x) :=
  etype_sub_core x y

/-- Owner: Muse. Due Day 2, 12:00. Excluding every anchor excludes every code. -/
theorem reduction (q t : Nat) [NeZero q] (ht : 0 < t)
    (h : ∀ b ∈ anchors q t, AnchorExcluded b) : ∀ c : List (Word q), ¬ IsCode c t :=
  reduction_core q t ht h

end Toroidal
