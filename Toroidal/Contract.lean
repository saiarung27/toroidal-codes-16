import Toroidal.Spec
/-! Shared definitions used across the proof. Core Lean only, and no theorems here, so every file that imports this one agrees on the same meanings. -/
namespace Toroidal

/-- Base-q number of a word, first coordinate most significant. -/
def idx {q : Nat} (x : Word q) : Nat :=
  ((x.1.val * q + x.2.1.val) * q + x.2.2.1.val) * q + x.2.2.2.val

/-- Insert into a list kept in decreasing order. -/
def insDesc (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if b ≤ a then a :: b :: l else b :: insDesc a l

/-- Sort into decreasing order. -/
def sortDesc : List Nat → List Nat
  | [] => []
  | a :: l => insDesc a (sortDesc l)

/-- Read a digit list in base q, most significant first. -/
def digits (q : Nat) (l : List Nat) : Nat := l.foldl (fun acc d => acc * q + d) 0

/-- Edge type: squared distance, then the number of the decreasing magnitude list. -/
def etype {q : Nat} (x y : Word q) : Nat × Nat :=
  (squared x y, digits q (sortDesc [mag x.1 y.1, mag x.2.1 y.2.1, mag x.2.2.1 y.2.2.1, mag x.2.2.2 y.2.2.2]))

/-- Type `s` is at least `h`: larger distance, or equal distance and smaller-or-equal number. -/
def atLeast (h s : Nat × Nat) : Bool := decide (h.1 < s.1) || (h.1 == s.1 && decide (s.2 ≤ h.2))

def zeroW (q : Nat) [NeZero q] : Word q := (0, 0, 0, 0)

/-- Coordinatewise difference `y - x` in Z_q^4. -/
def subW {q : Nat} (y x : Word q) : Word q :=
  (y.1 - x.1, y.2.1 - x.2.1, y.2.2.1 - x.2.2.1, y.2.2.2 - x.2.2.2)

/-- Every word, in increasing `idx` order. -/
def allWords (q : Nat) : List (Word q) :=
  (List.finRange q).flatMap fun a => (List.finRange q).flatMap fun b =>
    (List.finRange q).flatMap fun c => (List.finRange q).map fun d => (a, b, c, d)

/-- `b` equals the decreasing list of its own magnitudes. -/
def isCanonical {q : Nat} [NeZero q] (b : Word q) : Bool :=
  sortDesc [mag 0 b.1, mag 0 b.2.1, mag 0 b.2.2.1, mag 0 b.2.2.2] ==
    [b.1.val, b.2.1.val, b.2.2.1.val, b.2.2.2.val]

/-- Canonical anchor words at squared distance at least `t` from zero. -/
def anchors (q t : Nat) [NeZero q] : List (Word q) :=
  (allWords q).filter fun b => isCanonical b && decide (t ≤ squared (zeroW q) b)

/-- Adjacency under anchor `b`: edge type at least that of the edge from zero to `b`. -/
def Adj {q : Nat} [NeZero q] (b x y : Word q) : Prop :=
  atLeast (etype (zeroW q) b) (etype x y) = true

/-- No `k` distinct, pairwise adjacent words all lying in `S`. -/
def CliqueFree {q : Nat} [NeZero q] (b : Word q) (S : Word q → Prop) (k : Nat) : Prop :=
  ∀ c : List (Word q), c.Nodup → (∀ x ∈ c, S x) → c.Pairwise (Adj b) → c.length < k

/-- Membership in a bit mask indexed by `idx`. -/
def InMask {q : Nat} (m : Nat) (x : Word q) : Prop := m.testBit (idx x) = true

/-- The common neighbourhood of `0` and `b` holds no 14 mutually adjacent words. -/
def AnchorExcluded {q : Nat} [NeZero q] (b : Word q) : Prop :=
  CliqueFree b (fun x => Adj b (zeroW q) x ∧ Adj b b x) 14

/-- No `k`-clique inside the mask `V`. The chunk checker proves facts of this shape. -/
def NodeOK {q : Nat} [NeZero q] (b : Word q) (V k : Nat) : Prop := CliqueFree b (InMask V) k

end Toroidal
