import Toroidal.Contract
import Toroidal.Theory.Isometry
import Toroidal.Theory.Reduction
/-! Cross-agent interface. Starts as stubs. When an owner's real theorem lands, the owner
replaces its stub here by `import` of the real module (same name, same statement). -/
namespace Toroidal

/-- Owner: Muse. Due Day 1, 12:00. Edge types are translation invariant. Core Lean only. -/
theorem etype_sub {q : Nat} [NeZero q] (x y : Word q) :
    etype x y = etype (zeroW q) (subW y x) :=
  etype_sub_core x y

/-- Owner: Muse. Due Day 2, 12:00. Excluding every anchor excludes every code. -/
theorem reduction (q t : Nat) [NeZero q] (ht : 0 < t)
    (h : ∀ b ∈ anchors q t, AnchorExcluded b) : ∀ c : List (Word q), ¬ IsCode c t :=
  reduction_core q t ht h

/-- Owner: Duet. Due Day 1, 18:00. Adjacency mask of `x` under anchor `b`. This body is the
slow reference; Duet replaces it with the fast version. Users rely only on `adjMask_spec`. -/
def adjMask {q : Nat} [NeZero q] (b x : Word q) : Nat :=
  (allWords q).foldl
    (fun m y => if atLeast (etype (zeroW q) b) (etype x y) then m ||| (1 <<< idx y) else m) 0

/-- Owner: Duet. Due Day 1, 18:00. -/
theorem adjMask_spec {q : Nat} [NeZero q] (b x y : Word q) :
    InMask (adjMask b x) y ↔ Adj b x y := by
  sorry

end Toroidal
