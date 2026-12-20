import Toroidal.Contract

/-!
# Bits, word indices and masks (checker proof lane)

Core Lean only.  The kernel checker in `Tree.lean` spells every operation
with the GMP-backed primitives (`Nat.land`, `Nat.lor`, `Nat.xor`,
`Nat.shiftLeft`); the first lemmas below are the definitional bridges to
the `&&&` / `|||` / `^^^` / `<<<` notation that core's `testBit` simp set
is stated in.  The rest is what `Adj.lean` and `Sound.lean` need:
injectivity of `idx`, membership in `allWords`, symmetry of `Adj`, and
the bits of a mask folded up from a list of words.

`idx_inj` and `adj_symm` repeat short proofs that also live, private, in
`Toroidal/Peel/Sound.lean`.  They are re-proved here rather than imported
so that generated chunk files, which import the checker, do not drag in
the peel layer (and so there is no import cycle through `Interface`).
-/

namespace Toroidal.Checker

/-! ### Primitive spellings -/

theorem land_eq (m n : Nat) : Nat.land m n = m &&& n := rfl
theorem lor_eq (m n : Nat) : Nat.lor m n = m ||| n := rfl
theorem xor_eq (m n : Nat) : Nat.xor m n = m ^^^ n := rfl
theorem shiftLeft_eq' (m n : Nat) : Nat.shiftLeft m n = m <<< n := rfl

/-- A singleton mask has exactly one bit. -/
theorem testBit_singleton (i j : Nat) : (1 <<< i).testBit j = decide (j = i) := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
  omega

theorem testBit_singleton_iff {i j : Nat} :
    (1 <<< i).testBit j = true ↔ j = i := by
  rw [testBit_singleton]; simp

/-- Two masks with the same bits are equal. -/
theorem eq_of_testBit_iff {m n : Nat}
    (h : ∀ i, m.testBit i = true ↔ n.testBit i = true) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hm : m.testBit i <;> cases hn : n.testBit i <;> simp_all [h i]

/-! ### Word indices -/

private theorem digit_inj {q k d k' d' : Nat} (hd : d < q) (hd' : d' < q)
    (h : k * q + d = k' * q + d') : k = k' ∧ d = d' := by
  have hmod := congrArg (· % q) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at hmod
  have hq : 0 < q := by omega
  have hk : k * q = k' * q := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hq hk, hmod⟩

/-- `idx` is injective: a base-`q` number determines its four digits. -/
theorem idx_inj {q : Nat} {x y : Word q} (h : idx x = idx y) : x = y := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨a', b', c', d'⟩ := y
  simp only [idx] at h
  obtain ⟨h3, h4⟩ := digit_inj d.isLt d'.isLt h
  obtain ⟨h2, h3'⟩ := digit_inj c.isLt c'.isLt h3
  obtain ⟨h1, h2'⟩ := digit_inj b.isLt b'.isLt h2
  simp [Fin.ext h1, Fin.ext h2', Fin.ext h3', Fin.ext h4]

/-- Every word is listed in `allWords`. -/
theorem mem_allWords {q : Nat} (x : Word q) : x ∈ allWords q := by
  obtain ⟨a, b, c, d⟩ := x
  simp [allWords, List.finRange]

/-! ### Mask membership -/

theorem inMask_and {q : Nat} {m n : Nat} {x : Word q} :
    InMask (m &&& n) x ↔ InMask m x ∧ InMask n x := by
  simp [InMask]

theorem inMask_or {q : Nat} {m n : Nat} {x : Word q} :
    InMask (m ||| n) x ↔ InMask m x ∨ InMask n x := by
  simp [InMask]

/-- If `R &&& C = R` then every word of `R` is in `C`. -/
theorem inMask_of_land_eq {q : Nat} {R C : Nat} (h : R &&& C = R)
    {x : Word q} (hx : InMask R x) : InMask C x := by
  have : InMask (R &&& C) x := h.symm ▸ hx
  exact (inMask_and.mp this).2

/-- Clearing a set bit by xor: a word stays exactly when it was present
and is not the cleared index.  The checker checks the branch bit before
xoring it out, so this checked form is the one soundness needs. -/
theorem inMask_xor_singleton {q : Nat} {V i : Nat} (hi : V.testBit i = true)
    {x : Word q} :
    InMask (V ^^^ (1 <<< i)) x ↔ InMask V x ∧ idx x ≠ i := by
  unfold InMask
  rw [Nat.testBit_xor, testBit_singleton]
  by_cases h : idx x = i
  · subst h; simp [hi]
  · simp [h]

/-- A mask with no bit in common with `acc` contains no word of `acc`. -/
theorem not_inMask_of_land_eq_zero {q : Nat} {m acc : Nat}
    (h : m &&& acc = 0) {x : Word q} (hx : InMask acc x) : ¬ InMask m x := by
  intro hm
  have : InMask (m &&& acc) x := inMask_and.mpr ⟨hm, hx⟩
  rw [h] at this
  simp [InMask] at this

/-! ### Symmetry of adjacency -/

theorem mag_comm {q : Nat} (x y : Fin q) : mag x y = mag y x := by
  simp [mag, Nat.add_comm]

theorem adj_symm {q : Nat} [NeZero q] {b x y : Word q}
    (h : Adj b x y) : Adj b y x := by
  have e : etype y x = etype x y := by
    simp [etype, squared, term, mag_comm]
  unfold Adj at h ⊢
  rw [e]; exact h

/-! ### Masks folded up from lists of words -/

/-- The mask of a list of words. -/
def wordMask {q : Nat} (ws : List (Word q)) : Nat :=
  ws.foldl (fun m y => m ||| (1 <<< idx y)) 0

private theorem testBit_foldl_or {q : Nat} :
    ∀ (ws : List (Word q)) (acc i : Nat),
      (ws.foldl (fun m y => m ||| (1 <<< idx y)) acc).testBit i = true ↔
        acc.testBit i = true ∨ ∃ y ∈ ws, idx y = i
  | [], acc, i => by simp
  | y :: ws, acc, i => by
      have ih := testBit_foldl_or ws (acc ||| (1 <<< idx y)) i
      rw [List.foldl_cons, ih]
      simp only [Nat.testBit_or, Bool.or_eq_true, testBit_singleton_iff,
        List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr ⟨y, Or.inl rfl, h.symm⟩
        · obtain ⟨z, hz, hzi⟩ := h
          exact Or.inr ⟨z, Or.inr hz, hzi⟩
      · rintro (h | ⟨z, rfl | hz, hzi⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hzi.symm)
        · exact Or.inr ⟨z, hz, hzi⟩

theorem testBit_wordMask {q : Nat} {ws : List (Word q)} {i : Nat} :
    (wordMask ws).testBit i = true ↔ ∃ y ∈ ws, idx y = i := by
  have h := testBit_foldl_or ws 0 i
  simp only [wordMask, Nat.zero_testBit, Bool.false_eq_true, false_or] at h ⊢
  exact h

/-- The bits of a conditional fold, as in the reference `adjMask`. -/
theorem testBit_foldl_if {q : Nat} (p : Word q → Bool) :
    ∀ (ws : List (Word q)) (acc i : Nat),
      (ws.foldl (fun m y => if p y then m ||| (1 <<< idx y) else m) acc).testBit i = true ↔
        acc.testBit i = true ∨ ∃ y ∈ ws, p y = true ∧ idx y = i
  | [], acc, i => by simp
  | y :: ws, acc, i => by
      rw [List.foldl_cons]
      by_cases hp : p y = true
      · rw [if_pos hp, testBit_foldl_if p ws (acc ||| (1 <<< idx y)) i]
        simp only [Nat.testBit_or, Bool.or_eq_true, testBit_singleton_iff,
          List.mem_cons]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr ⟨y, Or.inl rfl, hp, h.symm⟩
          · obtain ⟨z, hz, hpz, hzi⟩ := h
            exact Or.inr ⟨z, Or.inr hz, hpz, hzi⟩
        · rintro (h | ⟨z, rfl | hz, hpz, hzi⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr hzi.symm)
          · exact Or.inr ⟨z, hz, hpz, hzi⟩
      · have hpf : p y = false := by cases h' : p y <;> simp_all
        rw [if_neg hp, testBit_foldl_if p ws acc i]
        simp only [List.mem_cons]
        constructor
        · rintro (h | ⟨z, hz, hpz, hzi⟩)
          · exact Or.inl h
          · exact Or.inr ⟨z, Or.inr hz, hpz, hzi⟩
        · rintro (h | ⟨z, rfl | hz, hpz, hzi⟩)
          · exact Or.inl h
          · rw [hpf] at hpz; contradiction
          · exact Or.inr ⟨z, hz, hpz, hzi⟩

end Toroidal.Checker
