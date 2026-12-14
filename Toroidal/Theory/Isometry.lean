import Toroidal.Contract

/-!
Symmetries of the torus: translations, signed coordinate permutations, and
the anchor reflection `x ↦ b - x`.

Core Lean only.  Duet imports the translation-invariance theorem from here
(via `Toroidal.Interface`), and `Toroidal.Peel` imports the symmetry types
and enumeration, so nothing in this file may use Mathlib.

Day 0 status: definitions are final; theorem proofs are `sorry` skeletons.
No theorem in this file is proved yet.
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

/-- Edge types are translation invariant.  This is Muse's `etype_sub`
obligation; `Toroidal.Interface` keeps its stub until this proof lands, then
re-exports this theorem under the interface name. -/
theorem etype_sub_core {q : Nat} [NeZero q] (x y : Word q) :
    etype x y = etype (zeroW q) (subW y x) := by
  sorry

theorem squared_translate {q : Nat} (a x y : Word q) :
    squared (translate a x) (translate a y) = squared x y := by
  sorry

theorem etype_translate {q : Nat} (a x y : Word q) :
    etype (translate a x) (translate a y) = etype x y := by
  sorry

theorem adj_translate {q : Nat} [NeZero q] (b a x y : Word q) :
    Adj b (translate a x) (translate a y) ↔ Adj b x y := by
  sorry

theorem translate_injective {q : Nat} (a : Word q) :
    ∀ x y : Word q, translate a x = translate a y → x = y := by
  sorry

theorem squared_reflect {q : Nat} (b x y : Word q) :
    squared (reflect b x) (reflect b y) = squared x y := by
  sorry

theorem etype_reflect {q : Nat} (b x y : Word q) :
    etype (reflect b x) (reflect b y) = etype x y := by
  sorry

theorem adj_reflect {q : Nat} [NeZero q] (b x y : Word q) :
    Adj b (reflect b x) (reflect b y) ↔ Adj b x y := by
  sorry

theorem reflect_injective {q : Nat} (b : Word q) :
    ∀ x y : Word q, reflect b x = reflect b y → x = y := by
  sorry

theorem squared_applySigned {q : Nat} [NeZero q] {p : SignedPerm}
    (hp : p.valid = true) (x y : Word q) :
    squared (applySigned p x) (applySigned p y) = squared x y := by
  sorry

theorem etype_applySigned {q : Nat} [NeZero q] {p : SignedPerm}
    (hp : p.valid = true) (x y : Word q) :
    etype (applySigned p x) (applySigned p y) = etype x y := by
  sorry

theorem adj_applySigned {q : Nat} [NeZero q] {p : SignedPerm}
    (hp : p.valid = true) (b x y : Word q) :
    Adj b (applySigned p x) (applySigned p y) ↔ Adj b x y := by
  sorry

theorem applySigned_injective {q : Nat} [NeZero q] {p : SignedPerm}
    (hp : p.valid = true) :
    ∀ x y : Word q, applySigned p x = applySigned p y → x = y := by
  sorry

theorem mem_allSignedPerms {p : SignedPerm} :
    p ∈ allSignedPerms ↔ p.valid = true := by
  sorry

theorem allSignedPerms_length : allSignedPerms.length = 384 := by
  sorry

theorem etype_applySym {q : Nat} [NeZero q] {b : Word q} {g : Symmetry}
    (hg : g ∈ stabilizer b) (x y : Word q) :
    etype (applySym b g x) (applySym b g y) = etype x y := by
  sorry

theorem adj_applySym {q : Nat} [NeZero q] {b : Word q} {g : Symmetry}
    (hg : g ∈ stabilizer b) (x y : Word q) :
    Adj b (applySym b g x) (applySym b g y) ↔ Adj b x y := by
  sorry

theorem applySym_injective {q : Nat} [NeZero q] {b : Word q} {g : Symmetry}
    (hg : g ∈ stabilizer b) :
    ∀ x y : Word q, applySym b g x = applySym b g y → x = y := by
  sorry

/-- Anchor symmetries preserve the common neighbourhood of `0` and `b`
(they either fix both endpoints or swap them). -/
theorem applySym_mem_common {q : Nat} [NeZero q] {b : Word q} {g : Symmetry}
    (hg : g ∈ stabilizer b) {x : Word q}
    (hx : Adj b (zeroW q) x ∧ Adj b b x) :
    Adj b (zeroW q) (applySym b g x) ∧ Adj b b (applySym b g x) := by
  sorry

end Toroidal
