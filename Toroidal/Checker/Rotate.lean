import Toroidal.Checker.Table

/-!
# Adjacency masks by digit-block rotation

This replaces the per-entry difference fold of `Table.lean`'s
`tableCheck` with one checked base mask per anchor and a proved
translation of that mask.  A word index is a four-digit base-`q`
number, so translating a mask by a word is four independent
rotations of digit blocks: blocks of `1`, `q`, `q*q` and `q*q*q`
bits, each block cyclically permuted inside its period.  One digit
rotation is two big-`Nat` shifts, the masks that keep each shift
inside its own period, and the low-digit mask built from a checked
digit-zero pattern by at most `q - 1` shift-and-or steps (the digit
being rotated by).  No table entry, no list, and no `etype` is
evaluated in a lookup.

What a generator writes, and what is checked:

* once per `q`: five literals (`RotateParams`: the full mask and
  the four digit-zero patterns), closed by `paramsCheck q P = true`
  with `decide +kernel`.  The reference patterns are recursive
  (`repeatMask`) and are recomputed only in that one check, never
  in a lookup; the lookup sees literals.
* once per anchor: one base-mask literal, closed by
  `baseCheck b base = true`, which recomputes the slow reference
  `adjMask b (zeroW q)` exactly once (`q^4` edge types, not
  `q^4` entries times the allowed differences).

`correct_of_rotationCheck` then gives the same `LookupCorrect`
statement the packed table met, so chunk loops and soundness are
unchanged.  Whether a rotation lookup is faster or slower than a
packed-table lookup inside a chunk is a measurement question, not
a correctness one; this file removes the table-correctness fold
and the table itself, and claims nothing about chunk speed beyond
the operation count above.  If a packed table turns out faster
inside chunks, `rotateEntriesCheck` below keeps it and still
replaces the difference fold: every entry is compared with one
rotation instead.

## Failure modes, considered first

* Spill between periods: shifting a mask left by `t*s` carries the
  top blocks of each period into the next period, and the
  complementary right shift borrows the other way.  Each shift is
  therefore masked to exactly the destination digits it gets
  right (digits `≥ t` for the left shift, digits `< t` for the
  right), and the result is masked with the full mask, so no bit
  at or above `q^4` survives however dirty the input mask is.
* `t = 0`: the low mask is `0`, the right-shift term vanishes and
  the left term is the mask itself, cleaned.  No special case.
* Wrong generator data: a wrong pattern, full mask or base mask
  makes its `Nat.beq` check `false`.  Nothing here trusts a
  literal; the parameters enter the theorem only through
  `paramsCheck`, the base only through equality with the
  reference `adjMask`.
* Kernel recomputation: the recursive pattern reference
  (`repeatMask`, up to `q^3` periods at block size 1) and the
  reference `adjMask` appear only in the two checks above.  If a
  generated file inlined `digitPattern` into the lookup instead
  of the checked literals, every lookup would rebuild the
  patterns; `rotateFind` takes `RotateParams` so the generated
  form is literals, and a generator must not fill those fields
  with `digitPattern` expressions.
* Invalid indices: for `q > 0`, `rotateFind` decodes each digit
  modulo `q`, so an index that is no word's `idx` still returns
  some mask inside the full mask rather than looping or spilling.
  `LookupCorrect` constrains
  only word indices, and that is all that is proved.
* Digit decoding: `idx` is `((a*q+b)*q+c)*q+d`; the decode is
  proved against that exact form, not against a `q^k` sum that
  could drift from `Contract.lean` by associativity.
* Subtraction direction: the bit of the translated mask at `y`
  is the base bit at `subW y x`, via `sub_val_cases` per
  coordinate (`e + t = d` or `e + t = d + q`), which is also the
  exact hypothesis shape of the one-digit rotation lemma, so the
  wrap case cannot be silently dropped.
* `q = 0` / empty words: every theorem that decodes a word has
  `[NeZero q]` or a word in hand (whose coordinates bound `q`
  away from zero); the pattern and rotation lemmas carry their
  bounds explicitly.

Core Lean only.
-/

namespace Toroidal.Checker

/-! ### Patterns -/

/-- `b` repeated `r` times with period `p`.  A reference for the
one-per-`q` check only; lookups use checked literals. -/
def repeatMask (p b : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => Nat.lor b (Nat.shiftLeft (repeatMask p b r) p)

/-- The digit-zero pattern for block size `s`: in each of `r`
periods of `q` blocks, the first block is all ones, the rest zero. -/
def digitPattern (r q s : Nat) : Nat := repeatMask (q * s) (2 ^ s - 1) r

/-- Checked literals for one `q`: the full `q^4`-bit mask and the
digit-zero patterns for block sizes `1`, `q`, `q*q`, `q*q*q`. -/
structure RotateParams where
  full : Nat
  pat1 : Nat
  patQ : Nat
  patQ2 : Nat
  patQ3 : Nat

/-- The one-per-`q` parameter check.  A generator closes this by
`decide +kernel` in a file shared by every anchor at that `q`. -/
def paramsCheck (q : Nat) (P : RotateParams) : Bool :=
  Nat.beq P.full (2 ^ (q * q * q * q) - 1) &&
  Nat.beq P.pat1 (digitPattern (q * q * q) q 1) &&
  Nat.beq P.patQ (digitPattern (q * q) q q) &&
  Nat.beq P.patQ2 (digitPattern q q (q * q)) &&
  Nat.beq P.patQ3 (digitPattern 1 q (q * q * q))

/-- Destinations whose digit is `< t`, from the digit-zero pattern
`P`: each step shifts the mask so far up one block and re-adds the
digit-zero blocks.  At most `q - 1` steps in a real lookup. -/
def lowMask (P s : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => Nat.lor P (Nat.shiftLeft (lowMask P s t) s)

/-- Rotate one digit (block size `s`, digit-zero pattern `P`, full
mask `F`) by `t`: the left shift supplies destination digits
`≥ t`, the right shift the wrapped digits `< t`, each masked to
its own destinations, and the result cleaned to `F`. -/
def rotDigit (q s P F t m : Nat) : Nat :=
  let L := lowMask P s t
  Nat.land
    (Nat.lor (Nat.land (Nat.shiftLeft m (t * s)) (Nat.xor F L))
      (Nat.land (Nat.shiftRight m ((q - t) * s)) L)) F

/-- Translate a mask by the four digits `a b c d`, most
significant last.  The digits are plain naturals; correctness
needs each `< q`. -/
def rotateMask (q : Nat) (P : RotateParams) (base a b c d : Nat) : Nat :=
  rotDigit q (q * q * q) P.patQ3 P.full a
    (rotDigit q (q * q) P.patQ2 P.full b
      (rotDigit q q P.patQ P.full c
        (rotDigit q 1 P.pat1 P.full d base)))

/-- The rotation lookup: decode the four base-`q` digits of the
index (modulo `q`, so invalid indices are harmless) and translate
the base mask by them.  This is a drop-in `find` for the chunk
loops: no table, one mask literal per anchor. -/
def rotateFind (q : Nat) (P : RotateParams) (base i : Nat) : Nat :=
  rotateMask q P base ((i / (q * q * q)) % q) ((i / (q * q)) % q)
    ((i / q) % q) (i % q)

/-- The one-per-anchor check: the base literal is the reference
adjacency mask of zero.  This is the only place `etype` runs. -/
def baseCheck {q : Nat} [NeZero q] (b : Word q) (base : Nat) : Bool :=
  Nat.beq base (adjMask b (zeroW q))

/-- Both checks together, for a generated file that does not split
the shared parameters from the anchor. -/
def rotationCheck {q : Nat} [NeZero q] (b : Word q) (P : RotateParams)
    (base : Nat) : Bool :=
  paramsCheck q P && baseCheck b base

/-! ### Arithmetic helpers -/

private theorem shiftRight_eq' (m n : Nat) : Nat.shiftRight m n = m >>> n := rfl

/-- A digit appended to a bounded prefix stays bounded. -/
private theorem bound_digit {k n q d : Nat} (hk : k < n) (hd : d < q) :
    k * q + d < n * q := by
  have h := Nat.mul_le_mul_right q hk
  simp [Nat.add_mul] at h; omega

private theorem pos_lt_period {q s d lo : Nat} (hd : d < q) (hlo : lo < s) :
    d * s + lo < q * s := bound_digit hd hlo

private theorem s_le_digit {s d : Nat} (hd : 0 < d) : s ≤ d * s := by
  cases d with
  | zero => omega
  | succ d => simp [Nat.succ_mul]

/-! ### Bits of the digit-zero pattern

Positions are carried decomposed as `hi * (q*s) + d*s + lo`:
period `hi`, digit `d`, offset `lo` inside the block.  Every
lemma below is in that form, so no division or modulus appears in
the rotation proof itself. -/

theorem testBit_digitPattern {q s : Nat} :
    ∀ {r hi d lo : Nat}, hi < r → d < q → lo < s →
      ((digitPattern r q s).testBit (hi * (q * s) + d * s + lo) = true ↔ d = 0)
  | 0, hi, _, _, hhi, _, _ => by omega
  | r + 1, 0, d, lo, _, hd, hlo => by
      have hlt : d * s + lo < q * s := pos_lt_period hd hlo
      simp only [digitPattern, repeatMask, lor_eq, shiftLeft_eq',
        Nat.zero_mul, Nat.zero_add, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro (h | ⟨hge, -⟩)
        · by_cases hd0 : d = 0
          · exact hd0
          · have := s_le_digit (s := s) (by omega : 0 < d)
            omega
        · omega
      · intro hd0
        subst hd0
        left; simp [hlo]
  | r + 1, hi + 1, d, lo, hhi, hd, hlo => by
      have ih := testBit_digitPattern (r := r) (hi := hi) (d := d) (lo := lo)
        (by omega) hd hlo
      have hpos : (hi + 1) * (q * s) + d * s + lo
          = (hi * (q * s) + d * s + lo) + q * s := by
        simp [Nat.add_mul]; omega
      have hs : s ≤ q * s := s_le_digit (by omega : 0 < q)
      simp only [digitPattern, repeatMask, lor_eq, shiftLeft_eq'] at ih ⊢
      rw [hpos]
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h | ⟨-, h⟩)
        · omega
        · have hsub : hi * (q * s) + d * s + lo + q * s - q * s
              = hi * (q * s) + d * s + lo := by omega
          rw [hsub] at h
          exact ih.mp h
      · intro hd0
        right
        have hsub : hi * (q * s) + d * s + lo + q * s - q * s
            = hi * (q * s) + d * s + lo := by omega
        simp [hsub, ih.mpr hd0]

/-- `P` has, at every decomposed position, exactly the digit-zero
bits.  The rotation lemmas take this, not the recursive reference,
so a checked literal and the reference are interchangeable. -/
def DigitPatternOK (r q s P : Nat) : Prop :=
  ∀ hi d lo, hi < r → d < q → lo < s →
    (P.testBit (hi * (q * s) + d * s + lo) = true ↔ d = 0)

theorem digitPattern_ok (r q s : Nat) : DigitPatternOK r q s (digitPattern r q s) :=
  fun _ _ _ hhi hd hlo => testBit_digitPattern hhi hd hlo

private theorem pos_sub_block {q s hi d lo : Nat} (hd : 0 < d) :
    hi * (q * s) + d * s + lo - s = hi * (q * s) + (d - 1) * s + lo := by
  cases d with
  | zero => omega
  | succ d => simp [Nat.succ_mul]; omega

/-- Bits of the low-digit mask: exactly the destinations whose
digit is `< t`.  No bound on `t` is needed: the only spill a step
can make is into digit zero of the next period, which is already
in the mask. -/
theorem testBit_lowMask {r q s P : Nat} (hP : DigitPatternOK r q s P) :
    ∀ {t hi d lo : Nat}, hi < r → d < q → lo < s →
      ((lowMask P s t).testBit (hi * (q * s) + d * s + lo) = true ↔ d < t)
  | 0, _, d, _, _, _, _ => by simp [lowMask]
  | t + 1, hi, d, lo, hhi, hd, hlo => by
      have ih := testBit_lowMask hP (t := t) (hi := hi) (d := d - 1) (lo := lo)
        hhi (by omega) hlo
      simp only [lowMask, lor_eq, shiftLeft_eq', Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h | ⟨-, h⟩)
        · have := (hP hi d lo hhi hd hlo).mp h; omega
        · by_cases hd0 : d = 0
          · omega
          · rw [pos_sub_block (by omega : 0 < d)] at h
            have := ih.mp h; omega
      · intro hdt
        by_cases hd0 : d = 0
        · exact Or.inl ((hP hi d lo hhi hd hlo).mpr hd0)
        · right
          have hge : s ≤ d * s := s_le_digit (by omega)
          rw [pos_sub_block (by omega : 0 < d)]
          exact ⟨by omega, ih.mpr (by omega)⟩

/-! ### One digit rotation -/

private theorem pos_sub_digit {q s hi d e t lo : Nat} (h : e + t = d) :
    hi * (q * s) + d * s + lo - t * s = hi * (q * s) + e * s + lo := by
  have hd : d * s = e * s + t * s := by rw [← h, Nat.add_mul]
  omega

private theorem pos_add_wrap {q s hi d e t lo : Nat} (ht : t ≤ q)
    (h : e + t = d + q) :
    (q - t) * s + (hi * (q * s) + d * s + lo) = hi * (q * s) + e * s + lo := by
  have h1 : q - t + d = e := by omega
  have h2 : (q - t) * s + d * s = e * s := by
    rw [← Nat.add_mul, h1]
  omega

/-- One digit rotation, at a decomposed destination.  The source
digit `e` is given by the two cases of `sub_val_cases` —
`e + t = d`, or the wrap `e + t = d + q` — and the rotated bit is
the source bit in both.  Only the full-mask bit at the destination
is assumed, so the same lemma serves all four places. -/
theorem testBit_rotDigit {r q s P F t m hi d e lo : Nat}
    (hP : DigitPatternOK r q s P)
    (hF : F.testBit (hi * (q * s) + d * s + lo) = true)
    (hhi : hi < r) (hd : d < q) (hlo : lo < s) (ht : t ≤ q)
    (hcase : e + t = d ∨ e + t = d + q) (he : e < q) :
    (rotDigit q s P F t m).testBit (hi * (q * s) + d * s + lo) = true ↔
      m.testBit (hi * (q * s) + e * s + lo) = true := by
  have hL := testBit_lowMask hP (t := t) (hi := hi) (d := d) (lo := lo) hhi hd hlo
  cases hcase with
  | inl h =>
      have hLf : (lowMask P s t).testBit (hi * (q * s) + d * s + lo) = false := by
        cases hb : (lowMask P s t).testBit (hi * (q * s) + d * s + lo) with
        | false => rfl
        | true => have := hL.mp hb; omega
      have hge : t * s ≤ hi * (q * s) + d * s + lo := by
        have := Nat.mul_le_mul_right s (show t ≤ d by omega); omega
      simp [rotDigit, land_eq, lor_eq, xor_eq, shiftLeft_eq', shiftRight_eq',
        hF, hLf, hge, pos_sub_digit h]
  | inr h =>
      have hLt : (lowMask P s t).testBit (hi * (q * s) + d * s + lo) = true :=
        hL.mpr (by omega)
      simp [rotDigit, land_eq, lor_eq, xor_eq, shiftLeft_eq', shiftRight_eq',
        hF, hLt, pos_add_wrap ht h]

/-- A rotation is clean: no bit outside the full mask survives,
however dirty the input. -/
theorem testBit_rotDigit_full {q s P F t m i : Nat}
    (h : (rotDigit q s P F t m).testBit i = true) : F.testBit i = true := by
  simp only [rotDigit, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2

/-! ### The four places of a word index

`idx` is `((A*q+B)*q+C)*q+D`.  Each place lemma rewrites that
exact form into the decomposed position of its block size and
applies `testBit_rotDigit`; nothing else knows the index layout. -/

private theorem bound2 {q A B : Nat} (hA : A < q) (hB : B < q) : A * q + B < q * q :=
  bound_digit hA hB

private theorem bound3 {q A B C : Nat} (hA : A < q) (hB : B < q) (hC : C < q) :
    (A * q + B) * q + C < q * q * q :=
  bound_digit (bound2 hA hB) hC

private theorem bound4 {q A B C D : Nat} (hA : A < q) (hB : B < q) (hC : C < q)
    (hD : D < q) : ((A * q + B) * q + C) * q + D < q * q * q * q :=
  bound_digit (bound3 hA hB hC) hD

private theorem pos_q3 (q A B C D : Nat) :
    ((A * q + B) * q + C) * q + D
      = 0 * (q * (q * q * q)) + A * (q * q * q) + ((B * q + C) * q + D) := by
  simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem pos_q2 (q A B C D : Nat) :
    ((A * q + B) * q + C) * q + D = A * (q * (q * q)) + B * (q * q) + (C * q + D) := by
  simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem pos_q (q A B C D : Nat) :
    ((A * q + B) * q + C) * q + D = (A * q + B) * (q * q) + C * q + D := by
  simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem pos_1 (q A B C D : Nat) :
    ((A * q + B) * q + C) * q + D = ((A * q + B) * q + C) * (q * 1) + D * 1 + 0 := by
  simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem rot_q3 {q P F t m A E B C D : Nat}
    (hP : DigitPatternOK 1 q (q * q * q) P)
    (hF : F.testBit (((A * q + B) * q + C) * q + D) = true)
    (hA : A < q) (hE : E < q) (hB : B < q) (hC : C < q) (hD : D < q)
    (ht : t ≤ q) (hcase : E + t = A ∨ E + t = A + q) :
    (rotDigit q (q * q * q) P F t m).testBit (((A * q + B) * q + C) * q + D) = true ↔
      m.testBit (((E * q + B) * q + C) * q + D) = true := by
  rw [pos_q3 q A B C D] at hF
  rw [pos_q3 q A B C D, pos_q3 q E B C D]
  exact testBit_rotDigit hP hF (by omega) hA (bound_digit (bound2 hB hC) hD) ht hcase hE

private theorem rot_q2 {q P F t m A B E C D : Nat}
    (hP : DigitPatternOK q q (q * q) P)
    (hF : F.testBit (((A * q + B) * q + C) * q + D) = true)
    (hA : A < q) (hB : B < q) (hE : E < q) (hC : C < q) (hD : D < q)
    (ht : t ≤ q) (hcase : E + t = B ∨ E + t = B + q) :
    (rotDigit q (q * q) P F t m).testBit (((A * q + B) * q + C) * q + D) = true ↔
      m.testBit (((A * q + E) * q + C) * q + D) = true := by
  rw [pos_q2 q A B C D] at hF
  rw [pos_q2 q A B C D, pos_q2 q A E C D]
  exact testBit_rotDigit hP hF hA hB (bound2 hC hD) ht hcase hE

private theorem rot_q {q P F t m A B C E D : Nat}
    (hP : DigitPatternOK (q * q) q q P)
    (hF : F.testBit (((A * q + B) * q + C) * q + D) = true)
    (hA : A < q) (hB : B < q) (hC : C < q) (hE : E < q) (hD : D < q)
    (ht : t ≤ q) (hcase : E + t = C ∨ E + t = C + q) :
    (rotDigit q q P F t m).testBit (((A * q + B) * q + C) * q + D) = true ↔
      m.testBit (((A * q + B) * q + E) * q + D) = true := by
  rw [pos_q q A B C D] at hF
  rw [pos_q q A B C D, pos_q q A B E D]
  exact testBit_rotDigit hP hF (bound2 hA hB) hC hD ht hcase hE

private theorem rot_1 {q P F t m A B C D E : Nat}
    (hP : DigitPatternOK (q * q * q) q 1 P)
    (hF : F.testBit (((A * q + B) * q + C) * q + D) = true)
    (hA : A < q) (hB : B < q) (hC : C < q) (hD : D < q) (hE : E < q)
    (ht : t ≤ q) (hcase : E + t = D ∨ E + t = D + q) :
    (rotDigit q 1 P F t m).testBit (((A * q + B) * q + C) * q + D) = true ↔
      m.testBit (((A * q + B) * q + C) * q + E) = true := by
  rw [pos_1 q A B C D] at hF
  rw [pos_1 q A B C D, pos_1 q A B C E]
  exact testBit_rotDigit hP hF (bound3 hA hB hC) hD (by omega) ht hcase hE

/-! ### Translation of a word mask, and correctness -/

private theorem params_of_check {q : Nat} {P : RotateParams}
    (h : paramsCheck q P = true) :
    P.full = 2 ^ (q * q * q * q) - 1 ∧ DigitPatternOK (q * q * q) q 1 P.pat1 ∧
      DigitPatternOK (q * q) q q P.patQ ∧ DigitPatternOK q q (q * q) P.patQ2 ∧
      DigitPatternOK 1 q (q * q * q) P.patQ3 := by
  simp only [paramsCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hF, h1⟩, hQ⟩, h2⟩, h3⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true hQ,
    Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3]
  exact ⟨Nat.eq_of_beq_eq_true hF, digitPattern_ok _ _ _, digitPattern_ok _ _ _,
    digitPattern_ok _ _ _, digitPattern_ok _ _ _⟩

/-- Translating any mask by a word, bit by bit: the bit at `y` is
the original bit at `subW y x`.  This is the whole content of the
rotation; adjacency enters only afterwards. -/
theorem testBit_rotateMask {q : Nat} {P : RotateParams}
    (hP : paramsCheck q P = true) (base : Nat) (x y : Word q) :
    (rotateMask q P base x.1.val x.2.1.val x.2.2.1.val x.2.2.2.val).testBit
        (idx y) = true ↔
      base.testBit (idx (subW y x)) = true := by
  obtain ⟨hFdef, h1, hQ, h2, h3⟩ := params_of_check hP
  obtain ⟨xa, xb, xc, xd⟩ := x
  obtain ⟨ya, yb, yc, yd⟩ := y
  have hFull : ∀ A B C D, A < q → B < q → C < q → D < q →
      P.full.testBit (((A * q + B) * q + C) * q + D) = true := by
    intro A B C D hA hB hC hD
    rw [hFdef, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (bound4 hA hB hC hD)
  simp only [rotateMask, idx, subW]
  rw [rot_q3 h3 (hFull _ _ _ _ ya.isLt yb.isLt yc.isLt yd.isLt)
      ya.isLt (ya - xa).isLt yb.isLt yc.isLt yd.isLt (by omega) (sub_val_cases ya xa),
    rot_q2 h2 (hFull _ _ _ _ (ya - xa).isLt yb.isLt yc.isLt yd.isLt)
      (ya - xa).isLt yb.isLt (yb - xb).isLt yc.isLt yd.isLt (by omega)
      (sub_val_cases yb xb),
    rot_q hQ (hFull _ _ _ _ (ya - xa).isLt (yb - xb).isLt yc.isLt yd.isLt)
      (ya - xa).isLt (yb - xb).isLt yc.isLt (yc - xc).isLt yd.isLt (by omega)
      (sub_val_cases yc xc),
    rot_1 h1 (hFull _ _ _ _ (ya - xa).isLt (yb - xb).isLt (yc - xc).isLt yd.isLt)
      (ya - xa).isLt (yb - xb).isLt (yc - xc).isLt yd.isLt (yd - xd).isLt (by omega)
      (sub_val_cases yd xd)]

private theorem div_digit {k q d : Nat} (hq : 0 < q) (hd : d < q) :
    (k * q + d) / q = k := by
  have h : k * q + d = d + q * k := by rw [Nat.mul_comm k q, Nat.add_comm]
  rw [h, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hd, Nat.zero_add]

private theorem mod_digit {k q d : Nat} (hd : d < q) : (k * q + d) % q = d := by
  have h : k * q + d = d + q * k := by rw [Nat.mul_comm k q, Nat.add_comm]
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

/-- Decoding a word index returns its coordinates, against the
exact `((a*q+b)*q+c)*q+d` form of `idx`. -/
theorem rotateFind_idx {q : Nat} [NeZero q] (P : RotateParams) (base : Nat)
    (x : Word q) :
    rotateFind q P base (idx x)
      = rotateMask q P base x.1.val x.2.1.val x.2.2.1.val x.2.2.2.val := by
  obtain ⟨a, b, c, d⟩ := x
  have hq : 0 < q := Nat.pos_of_neZero q
  have h1 : (((a.val * q + b.val) * q + c.val) * q + d.val) / q
      = (a.val * q + b.val) * q + c.val := div_digit hq d.isLt
  have h2 : (((a.val * q + b.val) * q + c.val) * q + d.val) / (q * q)
      = a.val * q + b.val := by
    rw [← Nat.div_div_eq_div_mul, h1]; exact div_digit hq c.isLt
  have h3 : (((a.val * q + b.val) * q + c.val) * q + d.val) / (q * q * q)
      = a.val := by
    rw [← Nat.div_div_eq_div_mul, h2]; exact div_digit hq b.isLt
  simp only [rotateFind, idx]
  rw [h3, h2, h1, Nat.mod_eq_of_lt a.isLt, mod_digit b.isLt, mod_digit c.isLt,
    mod_digit d.isLt]

theorem idx_lt {q : Nat} (x : Word q) : idx x < q * q * q * q :=
  bound4 x.1.isLt x.2.1.isLt x.2.2.1.isLt x.2.2.2.isLt

private theorem div_mul_add_mod (m q : Nat) : m / q * q + m % q = m := by
  have h := Nat.div_add_mod m q
  rwa [Nat.mul_comm] at h

/-- Every index below `q^4` is a word's index: the four digits,
least significant last.  This is what lets cleanliness (no bit at
or above `q^4`) finish the equality of masks. -/
theorem word_of_lt {q i : Nat} [NeZero q] (h : i < q * q * q * q) :
    ∃ y : Word q, idx y = i := by
  have hq : 0 < q := Nat.pos_of_neZero q
  have htop : i / q / q / q < q := by
    apply Nat.div_lt_of_lt_mul
    apply Nat.div_lt_of_lt_mul
    apply Nat.div_lt_of_lt_mul
    have he : q * q * q * q = q * (q * (q * q)) := by simp [Nat.mul_assoc]
    omega
  refine ⟨(⟨i / q / q / q, htop⟩, ⟨i / q / q % q, Nat.mod_lt _ hq⟩,
    ⟨i / q % q, Nat.mod_lt _ hq⟩, ⟨i % q, Nat.mod_lt _ hq⟩), ?_⟩
  simp only [idx]
  rw [div_mul_add_mod (i / q / q) q, div_mul_add_mod (i / q) q, div_mul_add_mod i q]

/-- A rotation lookup from checked parameters and the reference
base mask is correct.  No table entry is ever compared: the bit at
`y` is the base bit at `subW y x` (`testBit_rotateMask`), adjacency
is translation invariant (`etype_sub_core`), and outside `q^4`
both masks are clean. -/
theorem lookupCorrect_rotateFind {q : Nat} [NeZero q] {b : Word q}
    {P : RotateParams} {base : Nat} (hP : paramsCheck q P = true)
    (hbase : base = adjMask b (zeroW q)) :
    LookupCorrect b (rotateFind q P base) := by
  have hFdef := (params_of_check hP).1
  intro x
  rw [rotateFind_idx]
  apply eq_of_testBit_iff
  intro i
  by_cases hi : i < q * q * q * q
  · obtain ⟨y, rfl⟩ := word_of_lt hi
    have hadj : base.testBit (idx (subW y x)) = true ↔ Adj b x y := by
      rw [hbase]
      have h := adjMask_spec b (zeroW q) (subW y x)
      unfold InMask at h
      refine h.trans ?_
      unfold Adj
      rw [etype_sub_core x y]
    exact (testBit_rotateMask hP base x y).trans
      (hadj.trans (adjMask_spec b x y).symm)
  · constructor
    · intro h
      exfalso
      have hclean := testBit_rotDigit_full (F := P.full) h
      rw [hFdef, Nat.testBit_two_pow_sub_one] at hclean
      exact hi (of_decide_eq_true hclean)
    · intro h
      exfalso
      obtain ⟨y, hyi, -⟩ := testBit_adjMask.mp h
      have := idx_lt y
      omega

/-- The generated-file form, parameters shared: close
`paramsCheck q P = true` once per `q` and `baseCheck b base = true`
once per anchor, both by `decide +kernel`, and apply this. -/
theorem correct_of_baseCheck {q : Nat} [NeZero q] {b : Word q}
    {P : RotateParams} {base : Nat} (hP : paramsCheck q P = true)
    (hbase : baseCheck b base = true) :
    LookupCorrect b (rotateFind q P base) :=
  lookupCorrect_rotateFind hP (Nat.eq_of_beq_eq_true hbase)

/-- Both checks in one boolean, the same shape `tableCheck` had:
one decidable check per anchor, plus this theorem. -/
theorem correct_of_rotationCheck {q : Nat} [NeZero q] {b : Word q}
    {P : RotateParams} {base : Nat} (h : rotationCheck b P base = true) :
    LookupCorrect b (rotateFind q P base) := by
  simp only [rotationCheck, Bool.and_eq_true] at h
  exact correct_of_baseCheck h.1 h.2

/-! ### Keeping a stored table, checked by rotation

The hybrid, if chunk measurements favour a stored table: the
lookup stays whatever it was (packed blocks, a tree), and the
per-anchor correctness check compares each of the `q^4` entries
with one rotation of the checked base mask — no difference fold
anywhere. -/

/-- `find` and `rot` agree on `n` indices from `i`.  A plain
recursor loop, not a list, for the kernel. -/
def eqFindFrom (find rot : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => Nat.beq (find i) (rot i) && eqFindFrom find rot n (i + 1)

private theorem eq_of_eqFindFrom {find rot : Nat → Nat} :
    ∀ {n i j : Nat}, eqFindFrom find rot n i = true → j < n →
      find (i + j) = rot (i + j)
  | 0, _, _, _, hj => by omega
  | n + 1, i, 0, h, _ => by
      simp only [eqFindFrom, Bool.and_eq_true] at h
      simpa using Nat.eq_of_beq_eq_true h.1
  | n + 1, i, j + 1, h, hj => by
      simp only [eqFindFrom, Bool.and_eq_true] at h
      have := eq_of_eqFindFrom (n := n) (i := i + 1) (j := j) h.2 (by omega)
      have he : i + (j + 1) = i + 1 + j := by omega
      rwa [he]

/-- Every entry below `q^4` of a stored lookup is the rotation of
the base mask.  Entries at invalid indices above `q^4` are, as
ever, unconstrained. -/
def rotateEntriesCheck (q : Nat) (P : RotateParams) (base : Nat)
    (find : Nat → Nat) : Bool :=
  eqFindFrom find (rotateFind q P base) (q * q * q * q) 0

/-- A stored table that passes `rotateEntriesCheck` against a
checked base mask is correct: the fast replacement for
`tableCheck`, keeping whatever lookup the chunks prefer. -/
theorem correct_of_rotateEntriesCheck {q : Nat} [NeZero q] {b : Word q}
    {P : RotateParams} {base : Nat} {find : Nat → Nat}
    (hP : paramsCheck q P = true) (hbase : baseCheck b base = true)
    (h : rotateEntriesCheck q P base find = true) :
    LookupCorrect b find := by
  intro x
  have he := eq_of_eqFindFrom (n := q * q * q * q) (i := 0) (j := idx x) h (idx_lt x)
  simp only [Nat.zero_add] at he
  rw [he]
  exact correct_of_baseCheck hP hbase x

end Toroidal.Checker
