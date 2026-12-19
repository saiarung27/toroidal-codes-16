import Toroidal.Theory.Normalize

/-!
The least-edge reduction: excluding every anchor excludes every code.

Core Lean only; Mathlib turned out not to be needed.

Proof: a 16-word code has a least edge under the `atLeast` order on edge
types (smallest squared distance, and among those the largest magnitude
number, so every other edge is `atLeast` it).  Translating one endpoint to
zero and applying the sorter sends that edge to `0` and a canonical anchor
`b`, preserves every edge type, and sends the other fourteen words to a
14-clique in the common neighbourhood of `0` and `b` — exactly what
`AnchorExcluded b` forbids.
-/

namespace Toroidal

/-! ### The edge-type order (private) -/

private theorem atLeast_refl (a : Nat × Nat) : atLeast a a = true := by
  simp [atLeast]

private theorem atLeast_total (a b : Nat × Nat) :
    atLeast a b = true ∨ atLeast b a = true := by
  unfold atLeast
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem atLeast_trans {a b c : Nat × Nat}
    (h1 : atLeast a b = true) (h2 : atLeast b c = true) :
    atLeast a c = true := by
  unfold atLeast at h1 h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  omega

/-- A nonempty list has a least element under the edge-type order. -/
private theorem exists_least {α : Type} (k : α → Nat × Nat) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, atLeast (k x) (k y) = true
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp [atLeast_refl]⟩
  | a :: b :: l, _ => by
      obtain ⟨x, hx, hleast⟩ := exists_least k (l := b :: l) (by simp)
      by_cases h : atLeast (k a) (k x) = true
      · refine ⟨a, by simp, ?_⟩
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact atLeast_refl _
        · exact atLeast_trans h (hleast y hy)
      · have h2 : atLeast (k x) (k a) = true :=
          (atLeast_total (k a) (k x)).elim (fun hh => absurd hh h) id
        refine ⟨x, by simp [hx], ?_⟩
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact h2
        · exact hleast y hy

/-! ### Lists (private) -/

private theorem pairwise_rel_or {α : Type} {R : α → α → Prop} :
    ∀ {c : List α}, c.Pairwise R → ∀ {x y : α}, x ∈ c → y ∈ c → x ≠ y →
      R x y ∨ R y x
  | [], _, _, _, hx, _, _ => absurd hx (by simp)
  | a :: c, h, x, y, hx, hy, hne => by
      rw [List.pairwise_cons] at h
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hne
      · exact Or.inl (h.1 y hy)
      · exact Or.inr (h.1 x hx)
      · exact pairwise_rel_or h.2 hx hy hne

private theorem pairwise_of_forall {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y) →
      l.Pairwise R
  | [], _, _ => by simp
  | a :: l, hnd, h => by
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons]
      refine ⟨fun y hy => h a (by simp) y (by simp [hy])
          (fun e => hnd.1 (e ▸ hy)), ?_⟩
      exact pairwise_of_forall hnd.2
        (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))

private theorem nodup_map_injective {α β : Type} {f : α → β} {l : List α}
    (inj : ∀ x y, f x = f y → x = y) (nd : l.Nodup) : (l.map f).Nodup :=
  nd.map f (fun a b hab h => hab (inj a b h))

/-! ### Translating and normalising (private) -/

private theorem fin_sub_right_inj {q : Nat} {x y a : Fin q}
    (h : x - a = y - a) : x = y := by
  apply Fin.ext
  have hx := x.isLt; have hy := y.isLt; have ha := a.isLt
  have h1 := (x - a).isLt; have h2 := (y - a).isLt
  have hv : (x - a).val = (y - a).val := congrArg Fin.val h
  rcases sub_val_cases x a with c1 | c1 <;>
    rcases sub_val_cases y a with c2 | c2 <;> omega

private theorem fin_sub_sub {q : Nat} (x y a : Fin q) :
    (y - a) - (x - a) = y - x := by
  apply Fin.ext
  have hx := x.isLt; have hy := y.isLt; have ha := a.isLt
  have h1 := (x - a).isLt; have h2 := (y - a).isLt
  have h3 := ((y - a) - (x - a)).isLt; have h4 := (y - x).isLt
  rcases sub_val_cases (y - a) (x - a) with c1 | c1 <;>
    rcases sub_val_cases y a with c2 | c2 <;>
    rcases sub_val_cases x a with c3 | c3 <;>
    rcases sub_val_cases y x with c4 | c4 <;> omega

private theorem fin_sub_self' {q : Nat} [NeZero q] (x : Fin q) : x - x = 0 := by
  apply Fin.ext
  have hx := x.isLt; have h1 := (x - x).isLt
  have h0 : (0 : Fin q).val = 0 := rfl
  rcases sub_val_cases x x with c | c <;> omega

private theorem subW_self {q : Nat} [NeZero q] (u : Word q) :
    subW u u = zeroW q := by
  apply word_ext <;> simp [subW, zeroW, fin_sub_self']

private theorem etype_subW_subW {q : Nat} [NeZero q] (u x y : Word q) :
    etype (subW x u) (subW y u) = etype x y := by
  rw [etype_sub_core]
  have e : subW (subW y u) (subW x u) = subW y x := by
    apply word_ext <;> simp [subW, fin_sub_sub]
  rw [e]
  exact (etype_sub_core x y).symm

private theorem mag_commutative {q : Nat} (x y : Fin q) : mag x y = mag y x := by
  simp [mag, Nat.add_comm]

private theorem squared_comm {q : Nat} (x y : Word q) :
    squared y x = squared x y := by
  simp [squared, term, mag_commutative]

/-- Translate `u` to zero, then sort the image of `v` to its canonical
anchor. -/
private def normalizeFrom {q : Nat} [NeZero q] (u v x : Word q) : Word q :=
  applySigned (sorter (subW v u)) (subW x u)

private theorem etype_normalizeFrom {q : Nat} [NeZero q] (u v x y : Word q) :
    etype (normalizeFrom u v x) (normalizeFrom u v y) = etype x y := by
  unfold normalizeFrom
  rw [etype_applySigned (sorter_valid _)]
  exact etype_subW_subW u x y

private theorem normalizeFrom_injective {q : Nat} [NeZero q] (u v : Word q) :
    ∀ x y, normalizeFrom u v x = normalizeFrom u v y → x = y := by
  intro x y h
  have h2 : subW x u = subW y u :=
    applySigned_injective (sorter_valid _) _ _ h
  refine word_ext ?_ ?_ ?_ ?_
  · exact fin_sub_right_inj (congrArg Prod.fst h2)
  · exact fin_sub_right_inj (congrArg (fun w : Word q => w.2.1) h2)
  · exact fin_sub_right_inj (congrArg (fun w : Word q => w.2.2.1) h2)
  · exact fin_sub_right_inj (congrArg (fun w : Word q => w.2.2.2) h2)

private theorem normalizeFrom_self {q : Nat} [NeZero q] (u v : Word q) :
    normalizeFrom u v u = zeroW q := by
  unfold normalizeFrom
  rw [subW_self]
  exact applySigned_zero _

private theorem normalizeFrom_v {q : Nat} [NeZero q] (u v : Word q) :
    normalizeFrom u v v = canonicalWord (subW v u) :=
  applySigned_sorter _

/-! ### The reduction -/

/-- Muse's `reduction` obligation, with exactly the interface statement.
`Toroidal.Interface` re-exports this theorem under the interface name. -/
theorem reduction_core (q t : Nat) [NeZero q] (_ht : 0 < t)
    (h : ∀ b ∈ anchors q t, AnchorExcluded b) : ∀ c : List (Word q), ¬ IsCode c t := by
  intro c hc
  obtain ⟨hlen, hnd, hpair⟩ := hc
  -- The least ordered edge of the code.
  have hmem_pairs : ∀ p : Word q × Word q,
      p ∈ c.flatMap (fun x => (c.filter (fun y => decide (y ≠ x))).map (fun y => (x, y))) ↔
        p.1 ∈ c ∧ p.2 ∈ c ∧ p.2 ≠ p.1 := by
    intro p
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, y, ⟨hy, hne⟩, rfl⟩
      exact ⟨hx, hy, hne⟩
    · rintro ⟨h1, h2, hne⟩
      exact ⟨p.1, h1, p.2, ⟨h2, hne⟩, by cases p; rfl⟩
  have hnonempty :
      c.flatMap (fun x => (c.filter (fun y => decide (y ≠ x))).map (fun y => (x, y))) ≠ [] := by
    cases c with
    | nil => simp at hlen
    | cons a c =>
        cases c with
        | nil => simp at hlen
        | cons b c =>
            rw [List.nodup_cons] at hnd
            have hab : b ≠ a := fun e => hnd.1 (by simp [e])
            intro hempty
            have hmem : (a, b) ∈ (a :: b :: c).flatMap
                (fun x => ((a :: b :: c).filter (fun y => decide (y ≠ x))).map
                  (fun y => (x, y))) := by
              simp [List.mem_flatMap, List.mem_map, List.mem_filter, hab]
            rw [hempty] at hmem
            simp at hmem
  obtain ⟨⟨u, v⟩, hmem, hleast⟩ :=
    exists_least (fun p : Word q × Word q => etype p.1 p.2) hnonempty
  rw [hmem_pairs] at hmem
  obtain ⟨hu, hv, hvu⟩ := hmem
  have huv : u ≠ v := fun e => hvu e.symm
  have hleast' : ∀ x ∈ c, ∀ y ∈ c, x ≠ y →
      atLeast (etype u v) (etype x y) = true := by
    intro x hx y hy hne
    exact hleast (x, y) ((hmem_pairs (x, y)).mpr ⟨hx, hy, fun e => hne e.symm⟩)
  -- The anchor, and adjacency of every normalised pair.
  have hetype_b : etype (zeroW q) (canonicalWord (subW v u)) = etype u v := by
    rw [etype_canonicalWord]
    exact (etype_sub_core u v).symm
  have hadj : ∀ x ∈ c, ∀ y ∈ c, x ≠ y →
      Adj (canonicalWord (subW v u)) (normalizeFrom u v x) (normalizeFrom u v y) := by
    intro x hx y hy hne
    unfold Adj
    rw [hetype_b, etype_normalizeFrom]
    exact hleast' x hx y hy hne
  have hdist : t ≤ squared (zeroW q) (subW v u) := by
    have h1 : t ≤ squared u v := by
      rcases pairwise_rel_or hpair hu hv huv with hh | hh
      · exact hh
      · rw [squared_comm] at hh; exact hh
    have h2 := congrArg Prod.fst (etype_sub_core u v)
    simp only [etype] at h2
    omega
  -- The other fourteen words.
  have hv' : v ∈ c.erase u := (List.mem_erase_of_ne hvu).mpr hv
  have hlen14 : ((c.erase u).erase v).length = 14 := by
    rw [List.length_erase_of_mem hv', List.length_erase_of_mem hu, hlen]
  have hnd14 : ((c.erase u).erase v).Nodup := (hnd.erase u).erase v
  have hmem14 : ∀ x ∈ (c.erase u).erase v, x ∈ c ∧ x ≠ u ∧ x ≠ v := by
    intro x hx
    have hx1 : x ∈ c.erase u := List.mem_of_mem_erase hx
    refine ⟨List.mem_of_mem_erase hx1, ?_, ?_⟩
    · intro e; subst e; exact hnd.not_mem_erase hx1
    · intro e; subst e; exact (hnd.erase u).not_mem_erase hx
  have hexcl := h _ (canonicalWord_mem_anchors hdist)
  have hsmall := hexcl (((c.erase u).erase v).map (normalizeFrom u v))
    (nodup_map_injective (normalizeFrom_injective u v) hnd14) ?_ ?_
  · simp [hlen14] at hsmall
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hxc, hxu, hxv⟩ := hmem14 x hx
    constructor
    · have := hadj u hu x hxc (fun e => hxu e.symm)
      rwa [normalizeFrom_self] at this
    · have := hadj v hv x hxc (fun e => hxv e.symm)
      rwa [normalizeFrom_v] at this
  · apply pairwise_of_forall (nodup_map_injective (normalizeFrom_injective u v) hnd14)
    intro a ha b hb hne
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact hadj x (hmem14 x hx).1 y (hmem14 y hy).1
      (fun e => hne (by rw [e]))

end Toroidal
