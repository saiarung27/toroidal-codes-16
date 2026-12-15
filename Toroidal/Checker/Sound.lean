import Toroidal.Checker.Tree
import Toroidal.Util.ListForall

/-!
# Soundness of the chunk checker

`Toroidal.Checker.checkChunk_sound`: a chunk the kernel checker accepts
really proves `NodeOK b V k`, given a correct adjacency lookup (`LookupCorrect`, abstract over table
representation — see `Table.lean` and the 14 Dec optimization log) and the
statements of the chunks it references.  Core Lean only.  One checker change was needed and is flagged here:
`Tree.lean` now factors the final `Option.rec` of `checkChunk` into
`finish`, because with it inline the kernel deep-recurses rechecking any
proof that cases on the loop result (see `finish` there).  Format,
tokens, loops and fuel are unchanged; the cost is one delta step per
chunk, and `Example343`/`Test343` were rerun.

The checker is written for the kernel — `Nat.rec` loops with
function-valued motives, `Bool.rec` branching on GMP primitives, a
continuation-passing token reader — so the proof starts from equation
lemmas for the two loops.  Each is `rfl`: the recursors reduce
definitionally on a successor fuel, and writing the bodies out once,
here, is what keeps the rest of the proof ordinary.  The token reader
needs only one fact (`exists_of_readK`): whatever it does with blocks,
it hands the continuation some code and some remaining stream.  Packing,
block sizes and trailing tokens therefore never enter soundness; neither
do the tag values, beyond which branch of a `Bool.rec` was taken.

What the proof does have to handle, because the data is untrusted:

* arbitrary masks and arbitrary payload indices.  A branch, `NEW` or
  `PUT` index need not be `idx` of any word, and a correct table says
  nothing about entries at such indices.  Independence and the branch
  step are therefore stated over words: an invalid index contributes no
  word to a class, and a branch on an invalid index is handled by the
  "no clique word has this index" case.  Table entries are read through
  `Correct` only at an index known to be `idx` of a word.
* fuel.  Both loops are proved by induction on fuel; too little fuel
  returns `none`, never a wrong success.  The inline child and the
  continuation after it both run at the predecessor fuel, so one
  induction covers the whole tree.
* `REF`.  `refIs` is proved to mean the recomputed `(mask, k-1)` is an
  entry of `refs`, whose `NodeOK` fact is a hypothesis.
* leaves.  The invariant is a list of closed independent classes
  covering `cov`, the current independent class `acc`, and
  `classes + 1 = cnt`.  `PUT` preserves independence from the checked
  `find i &&& acc = 0`; at `END` the checked `cnt < k` and coverage
  bound any clique by the number of classes, since distinct clique
  words need distinct classes.

`rel_or_of_pairwise` repeats a short private proof from
`Toroidal/Peel/Sound.lean`, for the import reason given in `Bits.lean`.
-/

namespace Toroidal.Checker

/-! ### Equation lemmas for the kernel definitions (all `rfl`) -/

private theorem exists_of_readK {α : Type} {cur : Nat} {rest : List Nat}
    {k : Nat → Nat → List Nat → α} {r : α} (h : readK cur rest k = r) :
    ∃ c a l, k c a l = r := by
  unfold readK at h
  cases hb : Nat.beq cur 0 with
  | false => simp only [hb] at h; exact ⟨_, _, _, h⟩
  | true =>
    simp only [hb] at h
    cases rest with
    | nil => exact ⟨_, _, _, h⟩
    | cons blk rest' => exact ⟨_, _, _, h⟩

private theorem leafLoop_zero (find : Nat → Nat) (R k cnt acc cov cur : Nat)
    (rest : List Nat) : leafLoop find R k 0 cnt acc cov cur rest = none := rfl

private theorem leafLoop_succ (find : Nat → Nat) (R k f cnt acc cov cur : Nat)
    (rest : List Nat) :
    leafLoop find R k (f + 1) cnt acc cov cur rest =
    readK cur rest (fun c cur rest =>
        Bool.rec
          (Bool.rec
            (Bool.rec none
              (Bool.rec none (some (cur, rest))
                (Bool.rec false (Nat.beq (Nat.land R (Nat.lor cov acc)) R) (Nat.blt cnt k)))
              (Nat.beq (Nat.land c 7) 5))
            (leafLoop find R k f (cnt + 1) (Nat.shiftLeft 1 (Nat.shiftRight c 3))
              (Nat.lor cov acc) cur rest)
            (Nat.beq (Nat.land c 7) 3))
          (Bool.rec none
            (leafLoop find R k f cnt (Nat.lor acc (Nat.shiftLeft 1 (Nat.shiftRight c 3)))
              cov cur rest)
            (Nat.beq (Nat.land (find (Nat.shiftRight c 3)) acc) 0))
          (Nat.beq (Nat.land c 7) 4)) := rfl

private theorem nodeLoop_zero (find : Nat → Nat) (refs : List (Nat × Nat))
    (lf V k cur : Nat) (rest : List Nat) :
    nodeLoop find refs lf 0 V k cur rest = none := rfl

private theorem nodeLoop_kzero (find : Nat → Nat) (refs : List (Nat × Nat))
    (lf f V cur : Nat) (rest : List Nat) :
    nodeLoop find refs lf (f + 1) V 0 cur rest = none := rfl

private theorem nodeLoop_succ (find : Nat → Nat) (refs : List (Nat × Nat))
    (lf f V k' cur : Nat) (rest : List Nat) :
    nodeLoop find refs lf (f + 1) V (k' + 1) cur rest =
    readK cur rest (fun c cur1 rest1 =>
            Bool.rec
              (Bool.rec
                (Bool.rec none
                  (Bool.rec none (some (cur1, rest1)) (Nat.beq V 0))
                  (Nat.beq (Nat.land c 7) 5))
                (leafLoop find V (k' + 1) lf 1 (Nat.shiftLeft 1 (Nat.shiftRight c 3))
                  0 cur1 rest1)
                (Nat.beq (Nat.land c 7) 3))
              (Bool.rec none
                (readK cur1 rest1 fun c2 cur2 rest2 =>
                  Bool.rec
                    (Option.rec none
                      (fun p => nodeLoop find refs lf f
                        (Nat.xor V (Nat.shiftLeft 1 (Nat.shiftRight c 3))) (k' + 1) p.1 p.2)
                      (nodeLoop find refs lf f
                        (Nat.land (Nat.xor V (Nat.shiftLeft 1 (Nat.shiftRight c 3)))
                          (find (Nat.shiftRight c 3))) k' cur1 rest1))
                    (Bool.rec none
                      (nodeLoop find refs lf f
                        (Nat.xor V (Nat.shiftLeft 1 (Nat.shiftRight c 3))) (k' + 1)
                        cur2 rest2)
                      (refIs refs (Nat.shiftRight c2 3)
                        (Nat.land (Nat.xor V (Nat.shiftLeft 1 (Nat.shiftRight c 3)))
                          (find (Nat.shiftRight c 3))) k'))
                    (Nat.beq (Nat.land c2 7) 2))
                (bit V (Nat.shiftRight c 3)))
              (Nat.beq (Nat.land c 7) 1)) := rfl

private theorem bit_eq_true {m x : Nat} : bit m x = true ↔ m.testBit x = true := by
  show (Nat.beq ((m >>> x) &&& 1) 1 = true) ↔ _
  simp [Nat.testBit_to_div_mod, Nat.shiftRight_eq_div_pow]

/-- A successful `refIs` means the pair is an entry of `refs`. -/
private theorem mem_of_refIs {refs : List (Nat × Nat)} {j V k : Nat}
    (h : refIs refs j V k = true) : (V, k) ∈ refs := by
  induction refs generalizing j with
  | nil =>
      have h' : refIs ([] : List (Nat × Nat)) j V k = false := rfl
      rw [h'] at h; contradiction
  | cons r refs ih =>
    cases j with
    | zero =>
      obtain ⟨a, b⟩ := r
      have h' : Bool.rec false (Nat.beq b k) (Nat.beq a V) = true := h
      cases h1 : Nat.beq a V <;> rw [h1] at h'
      · contradiction
      · have ha : a = V := Nat.eq_of_beq_eq_true h1
        have hb : b = k := Nat.eq_of_beq_eq_true h'
        simp [ha, hb]
    | succ j =>
      have h' : refIs refs j V k = true := h
      exact List.mem_cons_of_mem r (ih h')

/-! ### Cliques, classes and counting -/

private theorem rel_or_of_pairwise {α : Type} {R : α → α → Prop} :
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
      · exact rel_or_of_pairwise h.2 hx hy hne

/-- No two distinct words of the mask are adjacent.  Bits that are not
`idx` of any word are simply not words of the mask. -/
private def Independent {q : Nat} [NeZero q] (b : Word q) (m : Nat) : Prop :=
  ∀ x y, InMask m x → InMask m y → x ≠ y → ¬ Adj b x y

private theorem independent_singleton {q : Nat} [NeZero q] (b : Word q) (i : Nat) :
    Independent b (1 <<< i) := by
  intro x y hx hy hne
  exfalso
  apply hne
  apply idx_inj
  have hx' : idx x = i := testBit_singleton_iff.mp hx
  have hy' : idx y = i := testBit_singleton_iff.mp hy
  rw [hx', hy']

/-- Distinct clique words need distinct independent classes. -/
private theorem clique_length_le {q : Nat} [NeZero q] {b : Word q} :
    ∀ (c : List (Word q)) (cs : List Nat),
      (∀ m ∈ cs, Independent b m) → c.Nodup → c.Pairwise (Adj b) →
      (∀ x ∈ c, ∃ m ∈ cs, InMask m x) → c.length ≤ cs.length := by
  intro c
  induction c with
  | nil => intro cs _ _ _ _; simp
  | cons x c ih =>
    intro cs hcs hnd hpair hcov
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hpair
    obtain ⟨m, hm, hxm⟩ := hcov x (by simp)
    have hle := ih (cs.erase m)
      (fun m' hm' => hcs m' (List.mem_of_mem_erase hm')) hnd.2 hpair.2 (by
        intro y hy
        obtain ⟨m', hm', hym'⟩ := hcov y (List.mem_cons_of_mem x hy)
        by_cases hmm : m' = m
        · exfalso
          subst hmm
          exact hcs _ hm x y hxm hym' (fun e => hnd.1 (e ▸ hy)) (hpair.1 y hy)
        · exact ⟨m', (List.mem_erase_of_ne hmm).mpr hm', hym'⟩)
    rw [List.length_erase_of_mem hm] at hle
    have hpos : 0 < cs.length := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

private theorem nodeOK_of_classes {q : Nat} [NeZero q] {b : Word q}
    {R k : Nat} {cs : List Nat} (hcs : ∀ m ∈ cs, Independent b m)
    (hlen : cs.length < k)
    (hcov : ∀ x : Word q, InMask R x → ∃ m ∈ cs, InMask m x) : NodeOK b R k := by
  intro c hnd hinside hpair
  have hle := clique_length_le c cs hcs hnd hpair (fun x hx => hcov x (hinside x hx))
  omega

/-- `PUT i`, with the checked `find i &&& acc = 0`, keeps the class
independent — including when `i` is no word's index, in which case no
word is added and the table entry is never read through `Correct`. -/
private theorem independent_put {q : Nat} [NeZero q] {b : Word q}
    {find : Nat → Nat} (hfind : LookupCorrect b find) {acc i : Nat}
    (hacc : Independent b acc) (hcheck : find i &&& acc = 0) :
    Independent b (acc ||| (1 <<< i)) := by
  intro x y hx hy hne hadj
  rcases inMask_or.mp hx with hx | hx <;> rcases inMask_or.mp hy with hy | hy
  · exact hacc x y hx hy hne hadj
  · -- y is the put word, x was already in the class
    have hyi : idx y = i := testBit_singleton_iff.mp hy
    have hfind : find i = adjMask b y := by rw [← hyi]; exact hfind y
    rw [hfind] at hcheck
    exact not_inMask_of_land_eq_zero hcheck hx ((adjMask_spec b y x).mpr (adj_symm hadj))
  · have hxi : idx x = i := testBit_singleton_iff.mp hx
    have hfind : find i = adjMask b x := by rw [← hxi]; exact hfind x
    rw [hfind] at hcheck
    exact not_inMask_of_land_eq_zero hcheck hy ((adjMask_spec b x y).mpr hadj)
  · exact independent_singleton b i x y hx hy hne hadj

/-! ### The leaf loop -/

private theorem leafLoop_sound {q : Nat} [NeZero q] {b : Word q}
    {find : Nat → Nat} (hfind : LookupCorrect b find) {R k : Nat} :
    ∀ (f cnt acc cov cur : Nat) (rest : List Nat) (p : Nat × List Nat)
      (cs : List Nat),
      cs.length + 1 = cnt → (∀ m ∈ cs, Independent b m) →
      (∀ x : Word q, InMask cov x → ∃ m ∈ cs, InMask m x) →
      Independent b acc →
      leafLoop find R k f cnt acc cov cur rest = some p → NodeOK b R k := by
  intro f
  induction f with
  | zero =>
    intro cnt acc cov cur rest p cs _ _ _ _ h
    rw [leafLoop_zero] at h; contradiction
  | succ f ih =>
    intro cnt acc cov cur rest p cs hcnt hcs hcov hacc h
    rw [leafLoop_succ] at h
    obtain ⟨c, cur, rest, h⟩ := exists_of_readK h
    simp only [land_eq, lor_eq, xor_eq, shiftLeft_eq'] at h
    cases htag4 : Nat.beq (c &&& 7) 4 <;> rw [htag4] at h
    · -- not PUT
      cases htag3 : Nat.beq (c &&& 7) 3 <;> rw [htag3] at h
      · -- not NEW either: END, or a rejected tag
        cases htag5 : Nat.beq (c &&& 7) 5 <;> rw [htag5] at h
        · contradiction
        · cases hblt : Nat.blt cnt k <;> rw [hblt] at h
          · contradiction
          · cases hcover : Nat.beq (R &&& (cov ||| acc)) R <;> rw [hcover] at h
            · contradiction
            · have hck : cnt < k := by
                have h' := hblt
                simp [Nat.blt] at h'
                omega
              have hR : R &&& (cov ||| acc) = R := Nat.eq_of_beq_eq_true hcover
              apply nodeOK_of_classes (cs := acc :: cs)
              · intro m hm
                rcases List.mem_cons.mp hm with rfl | hm
                · exact hacc
                · exact hcs m hm
              · simp only [List.length_cons]; omega
              · intro x hx
                rcases inMask_or.mp (inMask_of_land_eq hR hx) with hx | hx
                · obtain ⟨m, hm, hxm⟩ := hcov x hx
                  exact ⟨m, List.mem_cons_of_mem acc hm, hxm⟩
                · exact ⟨acc, by simp, hx⟩
      · -- NEW i: close the current class, open a singleton
        exact ih (cnt + 1) (1 <<< Nat.shiftRight c 3) (cov ||| acc) cur rest p
          (acc :: cs)
          (by simp only [List.length_cons]; omega)
          (by
            intro m hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact hacc
            · exact hcs m hm)
          (by
            intro x hx
            rcases inMask_or.mp hx with hx | hx
            · obtain ⟨m, hm, hxm⟩ := hcov x hx
              exact ⟨m, List.mem_cons_of_mem acc hm, hxm⟩
            · exact ⟨acc, by simp, hx⟩)
          (independent_singleton b _)
          h
    · -- PUT i, with its independence check
      cases hcheck : Nat.beq (find (Nat.shiftRight c 3) &&& acc) 0 <;>
        rw [hcheck] at h
      · contradiction
      · exact ih cnt (acc ||| (1 <<< Nat.shiftRight c 3)) cov cur rest p cs
          hcnt hcs hcov
          (independent_put hfind hacc (Nat.eq_of_beq_eq_true hcheck))
          h

/-! ### The node loop -/

/-- One branch step.  `i` is a checked set bit of `V`, but need not be
any word's index: then no clique word has index `i` and the continuation
alone applies.  The table is read through `Correct` only in the case
where a clique word `w` has `idx w = i`. -/
private theorem nodeOK_branch {q : Nat} [NeZero q] {b : Word q}
    {find : Nat → Nat} (hfind : LookupCorrect b find) {V k' i : Nat}
    (hi : V.testBit i = true)
    (hchild : NodeOK b ((V ^^^ (1 <<< i)) &&& find i) k')
    (hrest : NodeOK b (V ^^^ (1 <<< i)) (k' + 1)) : NodeOK b V (k' + 1) := by
  intro c hnd hinside hpair
  by_cases hmeet : ∃ w ∈ c, idx w = i
  · obtain ⟨w, hwc, hwi⟩ := hmeet
    have hsmall := hchild (c.erase w) (hnd.erase w) (by
      intro y hy
      have hyc : y ∈ c := List.mem_of_mem_erase hy
      have hyw : y ≠ w := fun e => hnd.not_mem_erase (e ▸ hy)
      have hyi : idx y ≠ i := by
        intro e
        exact hyw (idx_inj (by rw [e, hwi]))
      have hadj : Adj b w y := by
        have hrel := rel_or_of_pairwise hpair hwc hyc (fun e => hyw e.symm)
        exact hrel.elim id adj_symm
      refine inMask_and.mpr ⟨(inMask_xor_singleton hi).mpr ⟨hinside y hyc, hyi⟩, ?_⟩
      have hfind : find i = adjMask b w := by rw [← hwi]; exact hfind w
      rw [hfind]
      exact (adjMask_spec b w y).mpr hadj) (hpair.erase w)
    rw [List.length_erase_of_mem hwc] at hsmall
    have hpos : 0 < c.length := List.length_pos_of_mem hwc
    omega
  · apply hrest c hnd _ hpair
    intro x hx
    exact (inMask_xor_singleton hi).mpr
      ⟨hinside x hx, fun e => hmeet ⟨x, hx, e⟩⟩

private theorem nodeLoop_sound {q : Nat} [NeZero q] {b : Word q}
    {find : Nat → Nat} (hfind : LookupCorrect b find) {refs : List (Nat × Nat)}
    (hrefs : ∀ r ∈ refs, NodeOK b r.1 r.2) (lf : Nat) :
    ∀ (f V k cur : Nat) (rest : List Nat) (p : Nat × List Nat),
      nodeLoop find refs lf f V k cur rest = some p → NodeOK b V k := by
  intro f
  induction f with
  | zero =>
    intro V k cur rest p h
    rw [nodeLoop_zero] at h; contradiction
  | succ f ih =>
    intro V k cur rest p h
    cases k with
    | zero => rw [nodeLoop_kzero] at h; contradiction
    | succ k' =>
      rw [nodeLoop_succ] at h
      obtain ⟨c, cur1, rest1, h⟩ := exists_of_readK h
      simp only [land_eq, lor_eq, xor_eq, shiftLeft_eq'] at h
      cases htag1 : Nat.beq (c &&& 7) 1 <;> rw [htag1] at h
      · -- not a branch
        cases htag3 : Nat.beq (c &&& 7) 3 <;> rw [htag3] at h
        · cases htag5 : Nat.beq (c &&& 7) 5 <;> rw [htag5] at h
          · contradiction
          · -- END with no classes: nothing remains
            cases hV : Nat.beq V 0 <;> rw [hV] at h
            · contradiction
            · have hV0 : V = 0 := Nat.eq_of_beq_eq_true hV
              subst hV0
              intro c _ hinside _
              cases c with
              | nil => simp
              | cons x c =>
                have hx := hinside x (by simp)
                simp [InMask] at hx
        · -- NEW i: the leaf, with its first class open
          exact leafLoop_sound hfind lf 1 (1 <<< Nat.shiftRight c 3) 0 cur1 rest1 p []
            rfl (by simp)
            (by
              intro x hx
              simp [InMask] at hx)
            (independent_singleton b _)
            h
      · -- BR i, with its membership check
        cases hbit : bit V (Nat.shiftRight c 3) <;> rw [hbit] at h
        · contradiction
        · have hi : V.testBit (Nat.shiftRight c 3) = true := bit_eq_true.mp hbit
          obtain ⟨c2, cur2, rest2, h⟩ := exists_of_readK h
          cases htag2 : Nat.beq (c2 &&& 7) 2 <;> rw [htag2] at h
          · -- the child is inline, on the stream as it stood after BR;
            -- the continuation runs on what the child left
            cases hchild : nodeLoop find refs lf f
                ((V ^^^ (1 <<< Nat.shiftRight c 3)) &&& find (Nat.shiftRight c 3))
                k' cur1 rest1 <;> rw [hchild] at h
            · contradiction
            · exact nodeOK_branch hfind hi
                (ih _ k' cur1 rest1 _ hchild)
                (ih _ (k' + 1) _ _ p h)
          · -- REF j: the recomputed child statement must be in refs
            cases href : refIs refs (Nat.shiftRight c2 3)
                ((V ^^^ (1 <<< Nat.shiftRight c 3)) &&& find (Nat.shiftRight c 3))
                k' <;> rw [href] at h
            · contradiction
            · exact nodeOK_branch hfind hi
                (hrefs _ (mem_of_refIs href))
                (ih _ (k' + 1) cur2 rest2 p h)

/-- A successful `finish` came from a successful loop. -/
private theorem exists_some_of_finish {o : Res} (h : finish o = true) :
    ∃ p, o = some p := by
  cases o with
  | none => unfold finish at h; contradiction
  | some p => exact ⟨p, rfl⟩

/-- **Chunk soundness.**  An accepted chunk proves its `NodeOK`
statement, given a correct lookup for the anchor and one `NodeOK` fact
per referenced chunk (as the nested conjunction `Toroidal.ListForall`,
core Lean's replacement for Mathlib's `List.Forall`). -/
theorem checkChunk_sound {q : Nat} [NeZero q] (b : Word q) (find : Nat → Nat)
    (hfind : LookupCorrect b find) (V k : Nat) (toks : Tokens) (refs : List (Nat × Nat))
    (h : checkChunk find V k toks refs = true)
    (hrefs : ListForall (fun r => NodeOK b r.1 r.2) refs) : NodeOK b V k := by
  obtain ⟨p, hnode⟩ := exists_some_of_finish
    (o := nodeLoop find refs (fuel toks) (fuel toks) V k 0 toks) h
  exact nodeLoop_sound hfind (listForall_iff.mp hrefs) (fuel toks)
    (fuel toks) V k 0 toks p hnode

end Toroidal.Checker
