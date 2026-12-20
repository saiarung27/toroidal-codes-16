import Toroidal.Checker.Bits
import Toroidal.Theory.Isometry

/-!
# Adjacency masks

`Toroidal.adjMask` is the reference definition of an anchor's adjacency mask, and `Toroidal.adjMask_spec` states what it computes. `Toroidal.Interface` imports this file, so the names are available wherever the interface is. Core Lean only.

Performance, honestly: `adjMask` keeps the slow reference body (a fold
over all `q^4` words, one `etype` per word).  No faster body is proved
here, and replacing the body would not by itself make the kernel fast:
a digit-rotation or translated-differences body still recomputes the
anchor's allowed differences on every call, because the kernel has no
memo table a caller can rely on.  The place a single computation can be
shared is a check that takes the differences once, and that is what
`AdjTable.tableCheck` in `Table.lean` does, using
`Checker.translatedMask_allowedDiffs` below: the allowed differences
`{d | Adj b 0 d}` are computed once per anchor and every table entry is
compared with the mask of their translates, so no `etype` is evaluated
per entry.  Callers that evaluate `adjMask` itself in the kernel (the
peel checker, twice plus once per root) still pay the reference cost
per call; that cost is unmeasured at q = 8 and is a known open item,
not something this file claims to have fixed.
-/

namespace Toroidal

/-- Adjacency mask of `x` under anchor `b`: the slow reference fold over
every word.  Users rely only on `adjMask_spec`. -/
def adjMask {q : Nat} [NeZero q] (b x : Word q) : Nat :=
  (allWords q).foldl
    (fun m y => if atLeast (etype (zeroW q) b) (etype x y) then m ||| (1 <<< idx y) else m) 0

/-- The bits of `adjMask`, at an arbitrary index: exactly the indices of
the words adjacent to `x`. -/
theorem Checker.testBit_adjMask {q : Nat} [NeZero q] {b x : Word q} {i : Nat} :
    (adjMask b x).testBit i = true ↔ ∃ y, idx y = i ∧ Adj b x y := by
  have h := Checker.testBit_foldl_if
    (fun y => atLeast (etype (zeroW q) b) (etype x y)) (allWords q) 0 i
  simp only [adjMask, Nat.zero_testBit, Bool.false_eq_true, false_or] at h ⊢
  rw [h]
  constructor
  · rintro ⟨y, -, hp, hzi⟩
    exact ⟨y, hzi, hp⟩
  · rintro ⟨y, hzi, hp⟩
    exact ⟨y, Checker.mem_allWords y, hp, hzi⟩

theorem adjMask_spec {q : Nat} [NeZero q] (b x y : Word q) :
    InMask (adjMask b x) y ↔ Adj b x y := by
  unfold InMask
  rw [Checker.testBit_adjMask]
  constructor
  · rintro ⟨z, hz, hadj⟩
    have : z = y := Checker.idx_inj hz
    subst this; exact hadj
  · intro hadj
    exact ⟨y, rfl, hadj⟩

namespace Checker

/-! ### Allowed differences, computed once per anchor -/

/-- The differences an edge under anchor `b` may have: every `d` with
`Adj b 0 d`.  By translation invariance (`etype_sub_core`) an edge
`x → y` is adjacent exactly when `subW y x` is in this list. -/
def allowedDiffs {q : Nat} [NeZero q] (b : Word q) : List (Word q) :=
  (allWords q).filter fun d => atLeast (etype (zeroW q) b) (etype (zeroW q) d)

theorem mem_allowedDiffs {q : Nat} [NeZero q] {b d : Word q} :
    d ∈ allowedDiffs b ↔ Adj b (zeroW q) d := by
  simp [allowedDiffs, Adj, mem_allWords]

/-- The mask of the translates of a difference list by `x`. -/
def translatedMask {q : Nat} (ds : List (Word q)) (x : Word q) : Nat :=
  wordMask (ds.map (addW x))

private theorem fin_add_sub_cancel {q : Nat} (a c : Fin q) : a + (c - a) = c := by
  apply Fin.ext
  have hc := c.isLt
  have h2 : (a + (c - a)).val = (a.val + (c - a).val) % q := rfl
  rw [h2]
  rcases sub_val_cases c a with h | h
  · have : a.val + (c - a).val = c.val := by omega
    rw [this, Nat.mod_eq_of_lt hc]
  · have : a.val + (c - a).val = c.val + q := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

private theorem fin_add_zero {q : Nat} [NeZero q] (a : Fin q) : a + 0 = a := by
  apply Fin.ext
  have ha := a.isLt
  show (a.val + 0) % q = a.val
  simp [Nat.mod_eq_of_lt ha]

private theorem addW_subW {q : Nat} (x y : Word q) : addW x (subW y x) = y := by
  apply word_ext <;> simp [addW, subW, fin_add_sub_cancel]

private theorem translate_zeroW {q : Nat} [NeZero q] (x : Word q) :
    translate x (zeroW q) = x := by
  apply word_ext <;> simp [translate, addW, zeroW, fin_add_zero]

/-- The one computation a table check needs per entry: the adjacency
mask of `x` is the mask of the allowed differences translated by `x`.
No `etype` is evaluated on the left once `allowedDiffs b` is in hand. -/
theorem translatedMask_allowedDiffs {q : Nat} [NeZero q] (b x : Word q) :
    translatedMask (allowedDiffs b) x = adjMask b x := by
  apply eq_of_testBit_iff
  intro i
  rw [testBit_adjMask]
  unfold translatedMask
  rw [testBit_wordMask]
  constructor
  · rintro ⟨y, hy, hyi⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    refine ⟨addW x d, hyi, ?_⟩
    have hd' : Adj b (zeroW q) d := mem_allowedDiffs.mp hd
    have h := (adj_translate b x (zeroW q) d).mpr hd'
    rwa [translate_zeroW] at h
  · rintro ⟨y, hyi, hadj⟩
    refine ⟨y, ?_, hyi⟩
    rw [← addW_subW x y]
    apply List.mem_map.mpr
    refine ⟨subW y x, mem_allowedDiffs.mpr ?_, rfl⟩
    unfold Adj at hadj ⊢
    rwa [etype_sub_core x y] at hadj

end Checker
end Toroidal
