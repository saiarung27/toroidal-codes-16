import Toroidal.Contract

/-!
Symmetries of the torus: translations, signed coordinate permutations, and
the anchor reflection `x ↦ b - x`.

Core Lean only.  Duet imports the translation-invariance theorem from here
(via `Toroidal.Interface`), and `Toroidal.Peel` imports the symmetry types
and enumeration, so nothing in this file may use Mathlib.

Day 1 status: every theorem in this file is proved, with no `sorry`.
Injectivity is stated unfolded because `Function.Injective` is not in core
Lean 4.19.0.
-/

namespace Toroidal

/-- The `i`-th coordinate of a word.  Indices are `Fin 4`; the final branch
is index `3`. -/
def coord {q : Nat} (x : Word q) (i : Fin 4) : Fin q :=
  match i.val with
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | _ => x.2.2.2

/-- Coordinatewise addition in `Z_q^4`. -/
def addW {q : Nat} (x y : Word q) : Word q :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

/-- Translation by `a`. -/
def translate {q : Nat} (a x : Word q) : Word q := addW a x

/-- Reflection through the midpoint of the anchor pair: `x ↦ b - x`.
It swaps `0` and `b`. -/
def reflect {q : Nat} (b x : Word q) : Word q := subW b x

/--
A raw signed coordinate permutation.

* `src` gives, for output coordinates `0,1,2,3` in order, the input
  coordinate copied into that output coordinate.
* `neg` gives, in the same output order, whether that copied coordinate is
  negated in `Z_q`.

The structure deliberately also contains raw values whose `src` entries are
not distinct.  `SignedPerm.valid` is the exact validity test, and
`allSignedPerms` is the recomputed list of the 384 valid values.  Keeping
validity as data the kernel can recompute avoids trusting a proof field in
generated certificate data.
-/
structure SignedPerm where
  /-- Source coordinate for each output coordinate, in output order. -/
  src : Fin 4 × Fin 4 × Fin 4 × Fin 4
  /-- Negation flag for each output coordinate, in output order. -/
  neg : Bool × Bool × Bool × Bool
deriving BEq, DecidableEq, Repr

/-- A raw signed permutation is valid exactly when its four source
coordinates are distinct. -/
def SignedPerm.valid (p : SignedPerm) : Bool :=
  decide [p.src.1, p.src.2.1, p.src.2.2.1, p.src.2.2.2].Nodup

/-- Negate a residue when the flag is set.  Written as `0 - x` because core
Lean has no `Neg (Fin q)` instance for arbitrary `q`. -/
def signedCoord {q : Nat} [NeZero q] (neg : Bool) (x : Fin q) : Fin q :=
  if neg then (0 : Fin q) - x else x

/-- Apply a raw signed coordinate permutation.  The isometry theorems below
assume `p.valid = true`. -/
def applySigned {q : Nat} [NeZero q] (p : SignedPerm) (x : Word q) : Word q :=
  (signedCoord p.neg.1 (coord x p.src.1),
   signedCoord p.neg.2.1 (coord x p.src.2.1),
   signedCoord p.neg.2.2.1 (coord x p.src.2.2.1),
   signedCoord p.neg.2.2.2 (coord x p.src.2.2.2))

/-- The 24 source-coordinate orders.  Listed explicitly so the kernel does
not filter `4^4` raw orders with a `Nodup` decision on every `peelCheck`;
`mem_allSignedPerms` is the theorem that this list is complete. -/
def allPermSrcs : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3),
    (0, 1, 3, 2),
    (0, 2, 1, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
    (0, 3, 2, 1),
    (1, 0, 2, 3),
    (1, 0, 3, 2),
    (1, 2, 0, 3),
    (1, 2, 3, 0),
    (1, 3, 0, 2),
    (1, 3, 2, 0),
    (2, 0, 1, 3),
    (2, 0, 3, 1),
    (2, 1, 0, 3),
    (2, 1, 3, 0),
    (2, 3, 0, 1),
    (2, 3, 1, 0),
    (3, 0, 1, 2),
    (3, 0, 2, 1),
    (3, 1, 0, 2),
    (3, 1, 2, 0),
    (3, 2, 0, 1),
    (3, 2, 1, 0)]

/-- Every valid signed coordinate permutation: 24 orders times 16 sign
choices.  This list has 384 entries; that fact is a theorem below, not an
assumption built into the definition. -/
def allSignedPerms : List SignedPerm :=
  allPermSrcs.flatMap fun src =>
    [false, true].flatMap fun s0 =>
      [false, true].flatMap fun s1 =>
        [false, true].flatMap fun s2 =>
          [false, true].map fun s3 =>
            ({ src := src, neg := (s0, s1, s2, s3) } : SignedPerm)

/--
An anchor symmetry: a signed permutation, optionally followed by the
reflection `x ↦ b - x`.

* `perm` is the signed coordinate permutation, applied first.
* `reflected = false` means the symmetry is `perm` itself.
* `reflected = true` means the symmetry is `x ↦ b - perm x`.
-/
structure Symmetry where
  /-- Signed coordinate permutation applied first. -/
  perm : SignedPerm
  /-- Whether to follow `perm` by the anchor reflection. -/
  reflected : Bool
deriving BEq, DecidableEq, Repr

/-- Apply an anchor symmetry. -/
def applySym {q : Nat} [NeZero q] (b : Word q) (g : Symmetry) (x : Word q) : Word q :=
  if g.reflected then reflect b (applySigned g.perm x) else applySigned g.perm x

/--
The anchor group `G_b`, recomputed from `allSignedPerms`: every valid signed
permutation fixing `b`, each with and without the reflection.  Certificate
data never supplies this list.
-/
def stabilizer {q : Nat} [NeZero q] (b : Word q) : List Symmetry :=
  (allSignedPerms.filter fun p => applySigned p b == b).flatMap fun p =>
    [{ perm := p, reflected := false }, { perm := p, reflected := true }]

/-! ### Coordinate arithmetic (private)

`mag` depends only on the circular difference of the two residues.  The
`Fin` operations are first reduced to plain `Nat` case splits (no wrap, or
wrap by exactly `q`), and the circular-distance arithmetic is then done on
plain naturals, where `omega` can see everything. -/

private theorem mod_cases {a q : Nat} (h : a < q + q) :
    a % q = a ∨ a % q + q = a := by
  by_cases hlt : a < q
  · exact Or.inl (Nat.mod_eq_of_lt hlt)
  · right
    have h1 : a % q = (a - q) % q := Nat.mod_eq_sub_mod (by omega)
    rw [h1, Nat.mod_eq_of_lt (by omega)]; omega

private theorem add_val_cases {q : Nat} (x y : Fin q) :
    (x + y).val = x.val + y.val ∨ (x + y).val + q = x.val + y.val := by
  have hx := x.isLt; have hy := y.isLt
  have h := mod_cases (a := x.val + y.val) (q := q) (by omega)
  simpa [Fin.val_add] using h

private theorem sub_val_cases {q : Nat} (x y : Fin q) :
    (x - y).val + y.val = x.val ∨ (x - y).val + y.val = x.val + q := by
  have hx := x.isLt; have hy := y.isLt
  have h := mod_cases (a := q - y.val + x.val) (q := q) (by omega)
  have hv : (x - y).val = (q - y.val + x.val) % q := rfl
  omega

/-- `mag` on plain naturals, so the arithmetic below never has to unfold a
`Fin` operation. -/
private abbrev cmag (q u v : Nat) : Nat :=
  min (u - v + (v - u)) (q - (u - v + (v - u)))

private theorem mag_eq_cmag {q : Nat} (x y : Fin q) :
    mag x y = cmag q x.val y.val := rfl

private theorem cmag_add {q a x y u v : Nat} (ha : a < q) (hx : x < q)
    (hy : y < q) (hu : u < q) (hv : v < q)
    (h1 : u = a + x ∨ u + q = a + x) (h2 : v = a + y ∨ v + q = a + y) :
    cmag q u v = cmag q x y := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp only [cmag] <;> omega

private theorem cmag_sub {q b x y u v : Nat} (hx : x < q) (hy : y < q)
    (hu : u < q) (hv : v < q)
    (h1 : u + x = b ∨ u + x = b + q) (h2 : v + y = b ∨ v + y = b + q) :
    cmag q u v = cmag q x y := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp only [cmag] <;> omega

private theorem cmag_zero_sub {q x y v : Nat} (hx : x < q) (hy : y < q)
    (hv : v < q) (h1 : v + x = y ∨ v + x = y + q) :
    cmag q 0 v = cmag q x y := by
  rcases h1 with h1 | h1 <;> simp only [cmag] <;> omega

private theorem mag_add_add {q : Nat} (a x y : Fin q) :
    mag (a + x) (a + y) = mag x y := by
  rw [mag_eq_cmag, mag_eq_cmag]
  exact cmag_add a.isLt x.isLt y.isLt (a + x).isLt (a + y).isLt
    (add_val_cases a x) (add_val_cases a y)

private theorem mag_sub_sub {q : Nat} (b x y : Fin q) :
    mag (b - x) (b - y) = mag x y := by
  rw [mag_eq_cmag, mag_eq_cmag]
  exact cmag_sub x.isLt y.isLt (b - x).isLt (b - y).isLt
    (sub_val_cases b x) (sub_val_cases b y)

private theorem mag_zero_sub {q : Nat} [NeZero q] (x y : Fin q) :
    mag (0 : Fin q) (y - x) = mag x y := by
  rw [mag_eq_cmag, mag_eq_cmag]
  exact cmag_zero_sub x.isLt y.isLt (y - x).isLt (sub_val_cases y x)

private theorem mag_signedCoord {q : Nat} [NeZero q] (s : Bool) (x y : Fin q) :
    mag (signedCoord s x) (signedCoord s y) = mag x y := by
  cases s
  · rfl
  · exact mag_sub_sub 0 x y

private theorem fin_add_inj_iff {q : Nat} {a x y : Fin q} :
    a + x = a + y ↔ x = y := by
  constructor
  · intro h
    apply Fin.ext
    have hx := x.isLt; have hy := y.isLt; have ha := a.isLt
    have hu := (a + x).isLt; have hv := (a + y).isLt
    have hval : (a + x).val = (a + y).val := congrArg Fin.val h
    rcases add_val_cases a x with h1 | h1 <;>
      rcases add_val_cases a y with h2 | h2 <;> omega
  · intro h; rw [h]

private theorem fin_sub_inj_iff {q : Nat} {b x y : Fin q} :
    b - x = b - y ↔ x = y := by
  constructor
  · intro h
    apply Fin.ext
    have hx := x.isLt; have hy := y.isLt; have hb := b.isLt
    have hu := (b - x).isLt; have hv := (b - y).isLt
    have hval : (b - x).val = (b - y).val := congrArg Fin.val h
    rcases sub_val_cases b x with h1 | h1 <;>
      rcases sub_val_cases b y with h2 | h2 <;> omega
  · intro h; rw [h]

private theorem signedCoord_inj_iff {q : Nat} [NeZero q] {s : Bool}
    {x y : Fin q} : signedCoord s x = signedCoord s y ↔ x = y := by
  cases s
  · exact Iff.rfl
  · exact fin_sub_inj_iff

private theorem fin_sub_self {q : Nat} [NeZero q] (x : Fin q) :
    x - x = 0 := by
  apply Fin.ext
  have hx := x.isLt; have hu := (x - x).isLt
  have h0 : (0 : Fin q).val = 0 := rfl
  rcases sub_val_cases x x with h | h <;> omega

private theorem fin_sub_zero {q : Nat} [NeZero q] (x : Fin q) :
    x - 0 = x := by
  apply Fin.ext
  have hx := x.isLt; have hu := (x - (0 : Fin q)).isLt
  have h0 : (0 : Fin q).val = 0 := rfl
  rcases sub_val_cases x 0 with h | h <;> omega

private theorem signedCoord_zero {q : Nat} [NeZero q] (s : Bool) :
    signedCoord s (0 : Fin q) = 0 := by
  cases s
  · rfl
  · exact fin_sub_self 0

private theorem word_ext {q : Nat} {x y : Word q} (h1 : x.1 = y.1)
    (h2 : x.2.1 = y.2.1) (h3 : x.2.2.1 = y.2.2.1)
    (h4 : x.2.2.2 = y.2.2.2) : x = y := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨e, f, g, k⟩ := y
  simp_all

private theorem coord_zero {q : Nat} [NeZero q] (i : Fin 4) :
    coord (zeroW q) i = 0 := by
  unfold coord zeroW; split <;> rfl

private theorem applySigned_zero {q : Nat} [NeZero q] (p : SignedPerm) :
    applySigned p (zeroW q) = zeroW q := by
  apply word_ext <;> simp only [applySigned, coord_zero, signedCoord_zero] <;> rfl

private theorem reflect_self {q : Nat} [NeZero q] (b : Word q) :
    reflect b b = zeroW q := by
  apply word_ext <;> simp [reflect, subW, zeroW, fin_sub_self]

private theorem reflect_zero {q : Nat} [NeZero q] (b : Word q) :
    reflect b (zeroW q) = b := by
  apply word_ext <;> simp [reflect, subW, zeroW, fin_sub_zero]

/-! ### Sorting and the permutation enumeration (private) -/

/-- Inserting two values into a decreasing list commutes.  This is the one
fact about `sortDesc` the symmetry proofs need: `sortDesc` of a list is a
nest of `insDesc`s, so any reordering of the list is a chain of these
commutations, and `simp` orients the rule. -/
private theorem insDesc_comm (a b : Nat) :
    ∀ l : List Nat, insDesc a (insDesc b l) = insDesc b (insDesc a l)
  | [] => by
      by_cases h3 : a ≤ b <;> by_cases h4 : b ≤ a <;>
        simp [insDesc, h3, h4] <;> omega
  | c :: l => by
      have ih := insDesc_comm a b l
      by_cases h1 : c ≤ a <;> by_cases h2 : c ≤ b <;>
        by_cases h3 : a ≤ b <;> by_cases h4 : b ≤ a <;>
        simp [insDesc, h1, h2, h3, h4, ih] <;> omega

/-- The explicit list of 24 orders is complete: a valid source tuple is in
it.  Finite check over `4^4` tuples, done by the kernel. -/
private theorem src_mem_allPermSrcs {p : SignedPerm} (hp : p.valid = true) :
    p.src ∈ allPermSrcs := by
  have h : ∀ a b c d : Fin 4, decide [a, b, c, d].Nodup = true →
      (a, b, c, d) ∈ allPermSrcs := by decide +kernel
  exact h p.src.1 p.src.2.1 p.src.2.2.1 p.src.2.2.2 hp

private theorem valid_of_src_mem {p : SignedPerm}
    (h : p.src ∈ allPermSrcs) : p.valid = true := by
  have hall : ∀ s ∈ allPermSrcs,
      decide [s.1, s.2.1, s.2.2.1, s.2.2.2].Nodup = true := by
    decide +kernel
  exact hall p.src h

/-- Edge types are translation invariant.  This is Muse's `etype_sub`
obligation; `Toroidal.Interface` keeps its stub until this proof lands, then
re-exports this theorem under the interface name. -/
theorem etype_sub_core {q : Nat} [NeZero q] (x y : Word q) :
    etype x y = etype (zeroW q) (subW y x) := by
  simp [etype, squared, term, subW, zeroW, mag_zero_sub]

theorem squared_translate {q : Nat} (a x y : Word q) :
    squared (translate a x) (translate a y) = squared x y := by
  simp [squared, term, translate, addW, mag_add_add]

theorem etype_translate {q : Nat} (a x y : Word q) :
    etype (translate a x) (translate a y) = etype x y := by
  unfold etype; rw [squared_translate]; simp [translate, addW, mag_add_add]

theorem adj_translate {q : Nat} [NeZero q] (b a x y : Word q) :
    Adj b (translate a x) (translate a y) ↔ Adj b x y := by
  unfold Adj; rw [etype_translate]

theorem translate_injective {q : Nat} (a : Word q) :
    ∀ x y : Word q, translate a x = translate a y → x = y := by
  intro x y h
  obtain ⟨x1, x2, x3, x4⟩ := x; obtain ⟨y1, y2, y3, y4⟩ := y
  simp [translate, addW, fin_add_inj_iff, Prod.ext_iff] at h
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem squared_reflect {q : Nat} (b x y : Word q) :
    squared (reflect b x) (reflect b y) = squared x y := by
  simp [squared, term, reflect, subW, mag_sub_sub]

theorem etype_reflect {q : Nat} (b x y : Word q) :
    etype (reflect b x) (reflect b y) = etype x y := by
  unfold etype; rw [squared_reflect]; simp [reflect, subW, mag_sub_sub]

theorem adj_reflect {q : Nat} [NeZero q] (b x y : Word q) :
    Adj b (reflect b x) (reflect b y) ↔ Adj b x y := by
  unfold Adj; rw [etype_reflect]

theorem reflect_injective {q : Nat} (b : Word q) :
    ∀ x y : Word q, reflect b x = reflect b y → x = y := by
  intro x y h
  obtain ⟨x1, x2, x3, x4⟩ := x; obtain ⟨y1, y2, y3, y4⟩ := y
  simp [reflect, subW, fin_sub_inj_iff, Prod.ext_iff] at h
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem squared_applySigned {q : Nat} [NeZero q] {p : SignedPerm}
    (hp : p.valid = true) (x y : Word q) :
    squared (applySigned p x) (applySigned p y) = squared x y := by
  have h := src_mem_allPermSrcs hp
  simp only [allPermSrcs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp only [applySigned] <;> rw [h] <;>
    simp [squared, term, coord, mag_signedCoord] <;> omega

theorem etype_applySigned {q : Nat} [NeZero q] {p : SignedPerm}
    (hp : p.valid = true) (x y : Word q) :
    etype (applySigned p x) (applySigned p y) = etype x y := by
  unfold etype; rw [squared_applySigned hp]
  have h := src_mem_allPermSrcs hp
  simp only [allPermSrcs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [applySigned] <;> rw [h] <;>
    simp [coord, mag_signedCoord, sortDesc, insDesc_comm]

theorem adj_applySigned {q : Nat} [NeZero q] {p : SignedPerm}
    (hp : p.valid = true) (b x y : Word q) :
    Adj b (applySigned p x) (applySigned p y) ↔ Adj b x y := by
  unfold Adj; rw [etype_applySigned hp]

theorem applySigned_injective {q : Nat} [NeZero q] {p : SignedPerm}
    (hp : p.valid = true) :
    ∀ x y : Word q, applySigned p x = applySigned p y → x = y := by
  intro x y heq
  obtain ⟨x1, x2, x3, x4⟩ := x; obtain ⟨y1, y2, y3, y4⟩ := y
  have h := src_mem_allPermSrcs hp
  simp only [allPermSrcs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [applySigned] at heq <;> rw [h] at heq <;>
    simp [coord, signedCoord_inj_iff, Prod.ext_iff] at heq <;>
    simp [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]

theorem mem_allSignedPerms {p : SignedPerm} :
    p ∈ allSignedPerms ↔ p.valid = true := by
  constructor
  · intro h
    simp only [allSignedPerms, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at h
    obtain ⟨src, hsrc, n0, _, n1, _, n2, _, n3, _, rfl⟩ := h
    exact valid_of_src_mem hsrc
  · intro hp
    have h := src_mem_allPermSrcs hp
    obtain ⟨src, n0, n1, n2, n3⟩ := p
    simp only [allSignedPerms, List.mem_flatMap]
    refine ⟨src, h, ?_⟩
    cases n0 <;> cases n1 <;> cases n2 <;> cases n3 <;> simp

theorem allSignedPerms_length : allSignedPerms.length = 384 := by
  decide +kernel

/-- What membership in the recomputed stabilizer gives: a valid signed
permutation fixing the anchor.  The reflection flag is free. -/
private theorem stabilizer_perm {q : Nat} [NeZero q] {b : Word q}
    {g : Symmetry} (hg : g ∈ stabilizer b) :
    g.perm.valid = true ∧ applySigned g.perm b = b := by
  simp only [stabilizer, List.mem_flatMap, List.mem_filter, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at hg
  obtain ⟨p, ⟨hpmem, hpb⟩, rfl | rfl⟩ := hg <;>
    exact ⟨mem_allSignedPerms.mp hpmem, eq_of_beq hpb⟩

theorem etype_applySym {q : Nat} [NeZero q] {b : Word q} {g : Symmetry}
    (hg : g ∈ stabilizer b) (x y : Word q) :
    etype (applySym b g x) (applySym b g y) = etype x y := by
  have hv := (stabilizer_perm hg).1
  unfold applySym
  cases hr : g.reflected <;> simp [hr, etype_reflect, etype_applySigned hv]

theorem adj_applySym {q : Nat} [NeZero q] {b : Word q} {g : Symmetry}
    (hg : g ∈ stabilizer b) (x y : Word q) :
    Adj b (applySym b g x) (applySym b g y) ↔ Adj b x y := by
  unfold Adj; rw [etype_applySym hg]

theorem applySym_injective {q : Nat} [NeZero q] {b : Word q} {g : Symmetry}
    (hg : g ∈ stabilizer b) :
    ∀ x y : Word q, applySym b g x = applySym b g y → x = y := by
  have hv := (stabilizer_perm hg).1
  intro x y h
  unfold applySym at h
  cases hr : g.reflected <;> rw [hr] at h
  · exact applySigned_injective hv x y h
  · exact applySigned_injective hv x y (reflect_injective b _ _ h)

/-- Anchor symmetries preserve the common neighbourhood of `0` and `b`
(they either fix both endpoints or swap them). -/
theorem applySym_mem_common {q : Nat} [NeZero q] {b : Word q} {g : Symmetry}
    (hg : g ∈ stabilizer b) {x : Word q}
    (hx : Adj b (zeroW q) x ∧ Adj b b x) :
    Adj b (zeroW q) (applySym b g x) ∧ Adj b b (applySym b g x) := by
  obtain ⟨hv, hb⟩ := stabilizer_perm hg
  have e0 : etype (zeroW q) (applySigned g.perm x) = etype (zeroW q) x := by
    have h := etype_applySigned hv (zeroW q) x
    rwa [applySigned_zero] at h
  have eb : etype b (applySigned g.perm x) = etype b x := by
    have h := etype_applySigned hv b x
    rwa [hb] at h
  cases hr : g.reflected
  · simp only [applySym, hr, Bool.false_eq_true, if_false]
    unfold Adj at hx ⊢
    rw [e0, eb]; exact hx
  · have r0 : etype (zeroW q) (reflect b (applySigned g.perm x)) =
        etype b x := by
      have h := etype_reflect b b (applySigned g.perm x)
      rw [reflect_self, eb] at h; exact h
    have rb : etype b (reflect b (applySigned g.perm x)) =
        etype (zeroW q) x := by
      have h := etype_reflect b (zeroW q) (applySigned g.perm x)
      rw [reflect_zero, e0] at h; exact h
    simp only [applySym, hr, if_true]
    unfold Adj at hx ⊢
    rw [r0, rb]; exact ⟨hx.2, hx.1⟩

end Toroidal
