import Toroidal.Theory.Isometry

/-!
Normalising a difference word to its canonical anchor.

Core Lean only.  The sorter is constructed, not chosen: the same insertion
sort that `sortDesc` runs on magnitudes is run on coordinate indices keyed
by those magnitudes, so the sorted indices and the sorted magnitudes agree
by construction.  Signs then fold each coordinate to its magnitude.
-/

namespace Toroidal

/-- A magnitude, read back as a residue.  Magnitudes of residues are below
`q`, so the `% q` in this definition is only there to give core Lean the
`Fin q` bound without a proof field; `canonicalWord` theorems must discharge
it. -/
def magFin {q : Nat} [NeZero q] (m : Nat) : Fin q :=
  ⟨m % q, Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne q))⟩

/-- The canonical word of `d`: the decreasing list of the magnitudes of its
coordinates, read as a word.  The list from `sortDesc` always has four
entries; the fallback branches exist only to make the definition total in
core Lean and must be shown unreachable in the theorems below. -/
def canonicalWord {q : Nat} [NeZero q] (d : Word q) : Word q :=
  match sortDesc [mag 0 d.1, mag 0 d.2.1, mag 0 d.2.2.1, mag 0 d.2.2.2] with
  | [a, b, c, e] => (magFin a, magFin b, magFin c, magFin e)
  | _ => zeroW q

/-! ### Sorting indices by magnitude (private) -/

/-- `insDesc`, run on indices keyed by `m`. -/
private def insIdx (m : Fin 4 → Nat) (a : Fin 4) : List (Fin 4) → List (Fin 4)
  | [] => [a]
  | b :: l => if m b ≤ m a then a :: b :: l else b :: insIdx m a l

/-- `sortDesc`, run on indices keyed by `m`. -/
private def sortIdx (m : Fin 4 → Nat) : List (Fin 4) → List (Fin 4)
  | [] => []
  | a :: l => insIdx m a (sortIdx m l)

private theorem mem_insIdx {m : Fin 4 → Nat} {a x : Fin 4} :
    ∀ {l : List (Fin 4)}, x ∈ insIdx m a l ↔ x = a ∨ x ∈ l
  | [] => by simp [insIdx]
  | b :: l => by
      by_cases h : m b ≤ m a <;> simp [insIdx, h, mem_insIdx, or_left_comm, or_assoc]

private theorem length_insIdx {m : Fin 4 → Nat} {a : Fin 4} :
    ∀ (l : List (Fin 4)), (insIdx m a l).length = l.length + 1
  | [] => rfl
  | b :: l => by
      by_cases h : m b ≤ m a <;> simp [insIdx, h, length_insIdx l]

private theorem nodup_insIdx {m : Fin 4 → Nat} {a : Fin 4} :
    ∀ {l : List (Fin 4)}, a ∉ l → l.Nodup → (insIdx m a l).Nodup
  | [], _, _ => by simp [insIdx]
  | b :: l, ha, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [List.mem_cons, not_or] at ha
      by_cases h : m b ≤ m a
      · have e : insIdx m a (b :: l) = a :: b :: l := by simp [insIdx, h]
        rw [e, List.nodup_cons]
        exact ⟨by simp [ha.1, ha.2], List.nodup_cons.mpr hnd⟩
      · have e : insIdx m a (b :: l) = b :: insIdx m a l := by simp [insIdx, h]
        rw [e, List.nodup_cons]
        refine ⟨?_, nodup_insIdx ha.2 hnd.2⟩
        rw [mem_insIdx]
        exact fun hh => hh.elim (fun e => ha.1 e.symm) hnd.1

private theorem mem_sortIdx {m : Fin 4 → Nat} {x : Fin 4} :
    ∀ {l : List (Fin 4)}, x ∈ sortIdx m l ↔ x ∈ l
  | [] => by simp [sortIdx]
  | a :: l => by simp [sortIdx, mem_insIdx, mem_sortIdx]

private theorem length_sortIdx {m : Fin 4 → Nat} :
    ∀ (l : List (Fin 4)), (sortIdx m l).length = l.length
  | [] => rfl
  | a :: l => by simp [sortIdx, length_insIdx, length_sortIdx l]

private theorem nodup_sortIdx {m : Fin 4 → Nat} :
    ∀ {l : List (Fin 4)}, l.Nodup → (sortIdx m l).Nodup
  | [], _ => by simp [sortIdx]
  | a :: l, hnd => by
      rw [List.nodup_cons] at hnd
      exact nodup_insIdx (fun hh => hnd.1 (mem_sortIdx.mp hh)) (nodup_sortIdx hnd.2)

private theorem map_insIdx {m : Fin 4 → Nat} {a : Fin 4} :
    ∀ (l : List (Fin 4)), (insIdx m a l).map m = insDesc (m a) (l.map m)
  | [] => rfl
  | b :: l => by
      by_cases h : m b ≤ m a <;> simp [insIdx, insDesc, h, map_insIdx l]

private theorem map_sortIdx {m : Fin 4 → Nat} :
    ∀ (l : List (Fin 4)), (sortIdx m l).map m = sortDesc (l.map m)
  | [] => rfl
  | a :: l => by simp [sortIdx, sortDesc, map_insIdx, map_sortIdx l]

private theorem eq_four {α : Type} {l : List α} (h : l.length = 4) :
    ∃ a b c d, l = [a, b, c, d] := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < l.length)
  simp only [List.length_cons] at h
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < l.length)
  simp only [List.length_cons] at h
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < l.length)
  simp only [List.length_cons] at h
  obtain ⟨d, l, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < l.length)
  simp only [List.length_cons] at h
  have : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst this
  exact ⟨a, b, c, d, rfl⟩

/-! ### Folding a coordinate to its magnitude (private) -/

/-- Negate exactly when the residue is past halfway round the circle. -/
private def signFor {q : Nat} (x : Fin q) : Bool := decide (q - x.val < x.val)

private theorem mag_zero {q : Nat} [NeZero q] (x : Fin q) :
    mag 0 x = min x.val (q - x.val) := by
  simp [mag]

private theorem val_magFin_mag {q : Nat} [NeZero q] (x : Fin q) :
    (magFin (q := q) (mag 0 x)).val = mag 0 x := by
  have hx := x.isLt
  show mag 0 x % q = mag 0 x
  exact Nat.mod_eq_of_lt (by rw [mag_zero]; omega)

private theorem mag_magFin_mag {q : Nat} [NeZero q] (x : Fin q) :
    mag 0 (magFin (q := q) (mag 0 x)) = mag 0 x := by
  have hx := x.isLt
  rw [mag_zero, val_magFin_mag, mag_zero]
  omega

private theorem signedCoord_signFor {q : Nat} [NeZero q] (x : Fin q) :
    signedCoord (signFor x) x = magFin (mag 0 x) := by
  apply Fin.ext
  rw [val_magFin_mag, mag_zero]
  have hx := x.isLt
  by_cases h : q - x.val < x.val
  · have e : signedCoord (signFor x) x = (0 : Fin q) - x := by
      simp [signedCoord, signFor, h]
    rw [e]
    have h0 : (0 : Fin q).val = 0 := rfl
    rcases sub_val_cases (0 : Fin q) x with hc | hc <;> omega
  · have e : signedCoord (signFor x) x = x := by
      simp [signedCoord, signFor, h]
    rw [e]; omega

/-! ### `sortDesc` output is decreasing (private) -/

private theorem mem_insDesc {a x : Nat} :
    ∀ {l : List Nat}, x ∈ insDesc a l ↔ x = a ∨ x ∈ l
  | [] => by simp [insDesc]
  | b :: l => by
      by_cases h : b ≤ a <;> simp [insDesc, h, mem_insDesc, or_left_comm, or_assoc]

private theorem pairwise_insDesc {a : Nat} :
    ∀ {l : List Nat}, l.Pairwise (fun x y => y ≤ x) →
      (insDesc a l).Pairwise (fun x y => y ≤ x)
  | [], _ => by simp [insDesc]
  | b :: l, h => by
      rw [List.pairwise_cons] at h
      by_cases hb : b ≤ a
      · have e : insDesc a (b :: l) = a :: b :: l := by simp [insDesc, hb]
        rw [e, List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr h⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hb
        · exact Nat.le_trans (h.1 y hy) hb
      · have e : insDesc a (b :: l) = b :: insDesc a l := by simp [insDesc, hb]
        rw [e, List.pairwise_cons]
        refine ⟨?_, pairwise_insDesc h.2⟩
        intro y hy
        rw [mem_insDesc] at hy
        rcases hy with rfl | hy
        · omega
        · exact h.1 y hy

private theorem pairwise_sortDesc :
    ∀ (l : List Nat), (sortDesc l).Pairwise (fun x y => y ≤ x)
  | [] => by simp [sortDesc]
  | a :: l => pairwise_insDesc (pairwise_sortDesc l)

/-! ### The sorter -/

/-- A signed permutation taking `d` to `canonicalWord d`: coordinate indices
insertion-sorted by magnitude, each coordinate folded to its magnitude.
The fallback is unreachable (the sorted index list always has four
entries) and exists only to make the definition total. -/
def sorter {q : Nat} [NeZero q] (d : Word q) : SignedPerm :=
  match sortIdx (fun i => mag 0 (coord d i)) [0, 1, 2, 3] with
  | [i, j, k, l] =>
      { src := (i, j, k, l),
        neg := (signFor (coord d i), signFor (coord d j),
          signFor (coord d k), signFor (coord d l)) }
  | _ => { src := (0, 1, 2, 3), neg := (false, false, false, false) }

/-- The sorted indices, with everything the theorems below need. -/
private theorem sorter_spec {q : Nat} [NeZero q] (d : Word q) :
    ∃ i j k l : Fin 4,
      [i, j, k, l].Nodup ∧
      sorter d = ⟨(i, j, k, l),
        (signFor (coord d i), signFor (coord d j),
          signFor (coord d k), signFor (coord d l))⟩ ∧
      sortDesc [mag 0 d.1, mag 0 d.2.1, mag 0 d.2.2.1, mag 0 d.2.2.2] =
        [mag 0 (coord d i), mag 0 (coord d j),
          mag 0 (coord d k), mag 0 (coord d l)] := by
  obtain ⟨i, j, k, l, hlist⟩ :=
    eq_four (l := sortIdx (fun i => mag 0 (coord d i)) [0, 1, 2, 3]) (by rw [length_sortIdx]; rfl)
  have hnd : [i, j, k, l].Nodup := by
    have h := nodup_sortIdx (m := fun i => mag 0 (coord d i)) (l := [0, 1, 2, 3]) (by decide)
    rw [hlist] at h; exact h
  have hmap : sortDesc [mag 0 d.1, mag 0 d.2.1, mag 0 d.2.2.1, mag 0 d.2.2.2] =
      [mag 0 (coord d i), mag 0 (coord d j),
        mag 0 (coord d k), mag 0 (coord d l)] := by
    have h := map_sortIdx (m := fun i => mag 0 (coord d i)) [0, 1, 2, 3]
    rw [hlist] at h
    exact h.symm
  refine ⟨i, j, k, l, hnd, ?_, hmap⟩
  unfold sorter
  rw [hlist]

theorem sorter_valid {q : Nat} [NeZero q] (d : Word q) :
    (sorter d).valid = true := by
  obtain ⟨i, j, k, l, hnd, hs, -⟩ := sorter_spec d
  rw [hs]
  exact decide_eq_true hnd

theorem applySigned_sorter {q : Nat} [NeZero q] (d : Word q) :
    applySigned (sorter d) d = canonicalWord d := by
  obtain ⟨i, j, k, l, -, hs, hsort⟩ := sorter_spec d
  unfold canonicalWord
  rw [hsort, hs]
  simp [applySigned, signedCoord_signFor]

theorem canonicalWord_isCanonical {q : Nat} [NeZero q] (d : Word q) :
    isCanonical (canonicalWord d) = true := by
  obtain ⟨i, j, k, l, -, -, hsort⟩ := sorter_spec d
  have hpair := pairwise_sortDesc [mag 0 d.1, mag 0 d.2.1, mag 0 d.2.2.1, mag 0 d.2.2.2]
  rw [hsort] at hpair
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    and_true] at hpair
  have h1 : mag 0 (coord d j) ≤ mag 0 (coord d i) := hpair.1 _ (Or.inl rfl)
  have h2 : mag 0 (coord d k) ≤ mag 0 (coord d j) := hpair.2.1 _ (Or.inl rfl)
  have h3 : mag 0 (coord d l) ≤ mag 0 (coord d k) := hpair.2.2.1 _ rfl
  unfold canonicalWord isCanonical
  rw [hsort]
  simp [mag_magFin_mag, val_magFin_mag, sortDesc, insDesc, h1, h2, h3]

theorem squared_canonicalWord {q : Nat} [NeZero q] (d : Word q) :
    squared (zeroW q) (canonicalWord d) = squared (zeroW q) d := by
  have h := squared_applySigned (sorter_valid d) (zeroW q) d
  rw [applySigned_zero, applySigned_sorter] at h
  exact h

theorem etype_canonicalWord {q : Nat} [NeZero q] (d : Word q) :
    etype (zeroW q) (canonicalWord d) = etype (zeroW q) d := by
  have h := etype_applySigned (sorter_valid d) (zeroW q) d
  rw [applySigned_zero, applySigned_sorter] at h
  exact h

private theorem mem_allWords {q : Nat} (x : Word q) : x ∈ allWords q := by
  obtain ⟨a, b, c, d⟩ := x
  simp [allWords, List.finRange]

/-- A canonical word at squared distance at least `t` from zero is an anchor.
Stated for `canonicalWord d` so the reduction can apply it directly to a
normalised least edge. -/
theorem canonicalWord_mem_anchors {q t : Nat} [NeZero q] {d : Word q}
    (hd : t ≤ squared (zeroW q) d) : canonicalWord d ∈ anchors q t := by
  simp only [anchors, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨mem_allWords _, canonicalWord_isCanonical d,
    by rw [squared_canonicalWord]; exact hd⟩

end Toroidal
