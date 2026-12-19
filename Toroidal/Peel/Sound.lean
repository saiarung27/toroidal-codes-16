import Toroidal.Peel.Check
import Toroidal.Util.ListForall

/-!
Soundness of orbit elimination.  Core Lean only.

Statement-shape note: the plan writes the root hypothesis with
`List.Forall`, which does not exist in core Lean 4.19.0 (it is a
Batteries/Mathlib name), and `Toroidal.Peel` is core-only.  The hypothesis
below is the same content in core form: one Bool check plus one
`NodeOK b r.listed 13` fact per root.  `Toroidal.ListForall` and
`nodeOK_of_forall` at the end of this file let Dots supply those facts as
one nested conjunction anyway.

Proof: induction over the roots, generalising the alive mask, carrying the
invariant that the alive mask is preserved by every recomputed stabilizer
symmetry.  The initial common neighbourhood has that invariant by
`applySym_mem_common`.  Removing a checked orbit preserves it: the orbit
is duplicate-free and closed under an injective symmetry, so a pigeonhole
count shows no outside point can map into it.  A clique meeting the removed
orbit at `x` is sent by the checked witness to a clique through `z` inside
the current alive mask; its other points are neighbours of `z`, hence in
`listed`, and `NodeOK b listed 13` bounds them.  A clique avoiding the
orbit is handled by the remaining roots.  Adjacency-mask facts come only
from `adjMask_spec`; the body of `adjMask` is never unfolded.

CHECKER CHANGE, Phase 2 (flagged, 2026-12-14): the proof is
parameterized over the checker's mask function `M`, with the hypothesis
`hM : forall x, M x = adjMask b x` rewritten away at exactly the places
adjacency is used (one root subset, the initial alive set).
`anchorExcluded_of_peelRun` is the general theorem (proved `M`,
proved group, per-root decides); `anchorExcluded_of_peelM` is the
one-Bool form and
`anchorExcluded_of_peel` keeps its original statement, unweakened, as
the `M := adjMask b` wrapper.  The data format did not change.
-/

namespace Toroidal

/-! ### Masks and indices (private) -/

private theorem testBit_clearBit (m i j : Nat) :
    (clearBit m i).testBit j = (decide (j ≠ i) && m.testBit j) := by
  unfold clearBit
  by_cases h : m.testBit i = true
  · rw [if_pos h]
    by_cases hji : j = i
    · subst hji; simp [h]
    · have h2 : (1 <<< i).testBit j = false := by
        simp [Nat.shiftLeft_eq, hji, Ne.symm hji]
      simp [hji, h2]
  · have hm : m.testBit i = false := by cases h' : m.testBit i <;> simp_all
    rw [if_neg h]
    by_cases hji : j = i
    · subst hji; simp [hm]
    · simp [hji]

private theorem digit_inj {q k d k' d' : Nat} (hd : d < q) (hd' : d' < q)
    (h : k * q + d = k' * q + d') : k = k' ∧ d = d' := by
  have hmod := congrArg (· % q) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at hmod
  have hq : 0 < q := by omega
  have hk : k * q = k' * q := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hq hk, hmod⟩

private theorem idx_inj {q : Nat} {x y : Word q} (h : idx x = idx y) : x = y := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨a', b', c', d'⟩ := y
  simp only [idx] at h
  obtain ⟨h3, h4⟩ := digit_inj d.isLt d'.isLt h
  obtain ⟨h2, h3'⟩ := digit_inj c.isLt c'.isLt h3
  obtain ⟨h1, h2'⟩ := digit_inj b.isLt b'.isLt h2
  simp [Fin.ext h1, Fin.ext h2', Fin.ext h3', Fin.ext h4]

private theorem inMask_and {q : Nat} {m n : Nat} {x : Word q} :
    InMask (m &&& n) x ↔ InMask m x ∧ InMask n x := by
  simp [InMask]

private theorem inMask_removeWords {q : Nat} :
    ∀ (pts : List (Word q)) (A : Nat) (x : Word q),
      InMask (removeWords A pts) x ↔ InMask A x ∧ x ∉ pts
  | [], A, x => by simp [removeWords]
  | p :: pts, A, x => by
      have ih := inMask_removeWords pts (clearBit A (idx p)) x
      have hfold : removeWords A (p :: pts) = removeWords (clearBit A (idx p)) pts := rfl
      rw [hfold, ih]
      constructor
      · rintro ⟨hA, hpts⟩
        have hbit : (clearBit A (idx p)).testBit (idx x) = true := hA
        rw [testBit_clearBit] at hbit
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
        refine ⟨hbit.2, ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hbit.1 (by rw [h]), hpts⟩
      · rintro ⟨hA, hpts⟩
        simp only [List.mem_cons, not_or] at hpts
        refine ⟨?_, hpts.2⟩
        show (clearBit A (idx p)).testBit (idx x) = true
        rw [testBit_clearBit]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h => hpts.1 (idx_inj h), hA⟩

/-! ### Finite lists and cliques (private) -/

/-- The pigeonhole count from the abstract argument in `formal/Rules.lean`,
for an arbitrary element type. -/
private theorem pigeon {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have hx : x ∈ ys := sub (by simp)
    have ss : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by intro e; subst y; exact hn hy
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    have le := ih ht ss
    rw [List.length_erase_of_mem hx] at le
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (inj : ∀ x y, f x = f y → x = y) (nd : l.Nodup) : (l.map f).Nodup :=
  nd.map f (fun a b hab h => hab (inj a b h))

/-- A duplicate-free list closed under an injective map has no outside
point mapping into it.  This is what makes orbit removal preserve
stabilizer invariance, without needing group inverses. -/
private theorem mem_of_map_mem {α : Type} [DecidableEq α] {f : α → α}
    {O : List α} (inj : ∀ x y, f x = f y → x = y) (nd : O.Nodup)
    (closed : ∀ x ∈ O, f x ∈ O) {y : α} (h : f y ∈ O) : y ∈ O := by
  by_cases hy : y ∈ O
  · exact hy
  · exfalso
    have hnd : (f y :: O.map f).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, nodup_map_inj inj nd⟩
      intro hmem
      obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
      exact hy (inj y x hfx.symm ▸ hx)
    have hsub : f y :: O.map f ⊆ O := by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact closed x hx
    have le := pigeon hnd hsub
    simp at le; omega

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

private theorem mag_comm {q : Nat} (x y : Fin q) : mag x y = mag y x := by
  simp [mag, Nat.add_comm]

private theorem adj_symm {q : Nat} [NeZero q] {b x y : Word q}
    (h : Adj b x y) : Adj b y x := by
  have e : etype y x = etype x y := by
    simp [etype, squared, term, mag_comm]
  unfold Adj at h ⊢
  rw [e]; exact h

/-! ### One root (private) -/

/-- The alive mask is preserved by every recomputed stabilizer symmetry. -/
private def Invariant {q : Nat} [NeZero q] (b : Word q) (A : Nat) : Prop :=
  ∀ g ∈ stabilizer b, ∀ x, InMask A x → InMask A (applySym b g x)

private theorem peelRootCheck_spec {q : Nat} [NeZero q] {M : Word q → Nat}
    {b : Word q} {G : List Symmetry} {A A' : Nat} {r : PeelRoot q}
    (h : peelRootCheck M b G A r = some A') :
    A' = removeWords A (r.orbit.map Prod.fst) ∧
    (A &&& M r.z) &&& r.listed = A &&& M r.z ∧
    (r.orbit.map Prod.fst).Nodup ∧
    (∀ pw ∈ r.orbit, pw.2 ∈ G ∧ applySym b pw.2 pw.1 = r.z) ∧
    (∀ g ∈ G, ∀ x ∈ r.orbit.map Prod.fst, applySym b g x ∈ r.orbit.map Prod.fst) := by
  unfold peelRootCheck at h
  simp only [] at h
  split at h
  next hc =>
    have hA' : A' = removeWords A (r.orbit.map Prod.fst) := by
      exact (Option.some.inj h).symm
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨_, hsub⟩, _⟩, hnd⟩, horbit⟩, hclosed⟩ := hc
    refine ⟨hA', eq_of_beq hsub, of_decide_eq_true hnd, ?_, ?_⟩
    · intro pw hpw
      have := (List.all_eq_true.mp horbit) pw hpw
      simp only [Bool.and_eq_true] at this
      obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp this.1.2
      exact ⟨of_decide_eq_true hge ▸ hg, eq_of_beq this.2⟩
    · intro g hg x hx
      have h1 := (List.all_eq_true.mp hclosed) g hg
      have h2 := (List.all_eq_true.mp h1) x hx
      exact List.contains_iff_mem.mp h2
  next => contradiction

private theorem invariant_remove {q : Nat} [NeZero q] {b : Word q}
    {A : Nat} {r : PeelRoot q} (hinv : Invariant b A)
    (hnd : (r.orbit.map Prod.fst).Nodup)
    (hclosed : ∀ g ∈ stabilizer b, ∀ x ∈ r.orbit.map Prod.fst,
      applySym b g x ∈ r.orbit.map Prod.fst) :
    Invariant b (removeWords A (r.orbit.map Prod.fst)) := by
  intro g hg x hx
  rw [inMask_removeWords] at hx ⊢
  refine ⟨hinv g hg x hx.1, ?_⟩
  intro hmem
  exact hx.2 (mem_of_map_mem (applySym_injective hg) hnd (hclosed g hg) hmem)

private theorem cliqueFree_step {q : Nat} [NeZero q] {M : Word q → Nat}
    {b : Word q} (hM : ∀ x, M x = adjMask b x)
    {A A' : Nat} {r : PeelRoot q} (hinv : Invariant b A)
    (hcheck : peelRootCheck M b (stabilizer b) A r = some A')
    (hnode : NodeOK b r.listed 13) (hrest : CliqueFree b (InMask A') 14) :
    CliqueFree b (InMask A) 14 := by
  obtain ⟨hA', hsub, hnd, horbit, -⟩ := peelRootCheck_spec hcheck
  rw [hM] at hsub
  intro c hndc hinside hpair
  by_cases hmeet : ∃ x ∈ c, x ∈ r.orbit.map Prod.fst
  · obtain ⟨x, hxc, hxO⟩ := hmeet
    obtain ⟨pw, hpw, hpwx⟩ := List.mem_map.mp hxO
    have hpx : pw.1 = x := hpwx
    obtain ⟨hg, hgx⟩ := horbit pw hpw
    rw [hpx] at hgx
    have hinj : ∀ u v, (applySym b pw.2) u = (applySym b pw.2) v → u = v := applySym_injective hg
    have hzmem : r.z ∈ c.map (applySym b pw.2) := List.mem_map.mpr ⟨x, hxc, hgx⟩
    have hndmap : (c.map (applySym b pw.2)).Nodup := nodup_map_inj hinj hndc
    have hpairmap : (c.map (applySym b pw.2)).Pairwise (Adj b) :=
      hpair.map (applySym b pw.2) (fun u v huv => (adj_applySym hg u v).mpr huv)
    have hsmall := hnode ((c.map (applySym b pw.2)).erase r.z) (hndmap.erase r.z) ?_
      (hpairmap.erase r.z)
    · rw [List.length_erase_of_mem hzmem, List.length_map] at hsmall
      have hpos : 0 < c.length := List.length_pos_of_mem hxc
      omega
    · intro y hy
      have hymap : y ∈ c.map (applySym b pw.2) := List.mem_of_mem_erase hy
      obtain ⟨w, hwc, rfl⟩ := List.mem_map.mp hymap
      have hne : (applySym b pw.2) w ≠ r.z := by
        intro e
        exact hndmap.not_mem_erase (e ▸ hy)
      have hwx : w ≠ x := by
        intro e; apply hne; rw [e]; exact hgx
      have hadj : Adj b r.z ((applySym b pw.2) w) := by
        have hrel := rel_or_of_pairwise hpair hxc hwc (fun e => hwx e.symm)
        have hxz : Adj b x w := hrel.elim id adj_symm
        have := (adj_applySym hg x w).mpr hxz
        rwa [hgx] at this
      have hA : InMask A ((applySym b pw.2) w) := hinv pw.2 hg w (hinside w hwc)
      have hmask : InMask (adjMask b r.z) ((applySym b pw.2) w) := (adjMask_spec b r.z ((applySym b pw.2) w)).mpr hadj
      have hbit : ((A &&& adjMask b r.z) &&& r.listed).testBit (idx ((applySym b pw.2) w)) = true := by
        rw [hsub]; exact inMask_and.mpr ⟨hA, hmask⟩
      exact (inMask_and.mp hbit).2
  · apply hrest c hndc _ hpair
    intro x hx
    rw [hA', inMask_removeWords]
    exact ⟨hinside x hx, fun hO => hmeet ⟨x, hx, hO⟩⟩

private theorem cliqueFree_roots {q : Nat} [NeZero q] {M : Word q → Nat}
    {b : Word q} (hM : ∀ x, M x = adjMask b x) :
    ∀ (roots : List (PeelRoot q)) (A : Nat), Invariant b A →
      peelRootsCheck M b (stabilizer b) A roots = some 0 →
      (∀ r ∈ roots, NodeOK b r.listed 13) → CliqueFree b (InMask A) 14
  | [], A, _, hcheck, _ => by
      have hA : A = 0 := Option.some.inj hcheck
      intro c _ hinside _
      cases c with
      | nil => simp
      | cons x c =>
          have hx := hinside x (by simp)
          rw [hA] at hx
          simp [InMask] at hx
  | r :: roots, A, hinv, hcheck, hroots => by
      simp only [peelRootsCheck] at hcheck
      cases hroot : peelRootCheck M b (stabilizer b) A r with
      | none => rw [hroot] at hcheck; contradiction
      | some A' =>
          rw [hroot] at hcheck
          obtain ⟨hA', -, hnd, -, hclosed⟩ := peelRootCheck_spec hroot
          have hinv' : Invariant b A' := hA' ▸ invariant_remove hinv hnd hclosed
          exact cliqueFree_step hM hinv hroot (hroots r (by simp))
            (cliqueFree_roots hM roots A' hinv' hcheck
              (fun s hs => hroots s (by simp [hs])))

/-- A peel run with a mask function `M` proved equal to `adjMask b`
everywhere and a group `G` proved equal to `stabilizer b`, plus one
`NodeOK` fact per root, excludes the anchor.  This is the generated
form: `M` is the proved rotation lookup (`hM` is exactly
`LookupCorrect`), `G` a literal closed by one decide, and the run is
chained from one decide per root, because a single whole-anchor
decide's kernel cache grows past memory at q = 6 (see
`Toroidal.Peel.Check`).  Nothing about `M` or `G` is trusted. -/
theorem anchorExcluded_of_peelRun {q : Nat} [NeZero q] (M : Word q → Nat)
    (G : List Symmetry) (b : Word q) (hM : ∀ x, M x = adjMask b x)
    (hG : G = stabilizer b) (d : PeelData q)
    (hrun0 : peelRootsCheck M b G (M (zeroW q) &&& M b) d.roots = some 0)
    (hroots : ∀ r ∈ d.roots, NodeOK b r.listed 13) : AnchorExcluded b := by
  have hrun : peelRootsCheck M b (stabilizer b)
      (adjMask b (zeroW q) &&& adjMask b b) d.roots = some 0 := by
    rw [hG, hM, hM] at hrun0
    exact hrun0
  have hinv : Invariant b (adjMask b (zeroW q) &&& adjMask b b) := by
    intro g hg x hx
    rw [inMask_and] at hx ⊢
    have hcommon := applySym_mem_common hg
      ⟨(adjMask_spec b (zeroW q) x).mp hx.1, (adjMask_spec b b x).mp hx.2⟩
    exact ⟨(adjMask_spec b (zeroW q) _).mpr hcommon.1,
      (adjMask_spec b b _).mpr hcommon.2⟩
  have hfree := cliqueFree_roots hM d.roots _ hinv hrun hroots
  intro c hnd hinside hpair
  apply hfree c hnd _ hpair
  intro x hx
  rw [inMask_and]
  exact ⟨(adjMask_spec b (zeroW q) x).mpr (hinside x hx).1,
    (adjMask_spec b b x).mpr (hinside x hx).2⟩

/-- A peel certificate checked in one Bool with a mask function `M`
proved equal to `adjMask b` everywhere, plus one `NodeOK` fact per
root, excludes the anchor.  Small and empty anchors use this;
generated nonempty anchors use `anchorExcluded_of_peelRun`. -/
theorem anchorExcluded_of_peelM {q : Nat} [NeZero q] (M : Word q → Nat)
    (b : Word q) (hM : ∀ x, M x = adjMask b x) (d : PeelData q)
    (hcheck : peelCheckM M b d = true)
    (hroots : ∀ r ∈ d.roots, NodeOK b r.listed 13) : AnchorExcluded b :=
  anchorExcluded_of_peelRun M (stabilizer b) b hM rfl d (eq_of_beq hcheck) hroots

/-- A checked peel certificate, plus one `NodeOK` fact per root, excludes
the anchor.  The original statement, unweakened: the `M := adjMask b`
case of `anchorExcluded_of_peelM`. -/
theorem anchorExcluded_of_peel {q : Nat} [NeZero q] (b : Word q) (d : PeelData q)
    (hcheck : peelCheck b d = true)
    (hroots : ∀ r ∈ d.roots, NodeOK b r.listed 13) : AnchorExcluded b :=
  anchorExcluded_of_peelM (adjMask b) b (fun _ => rfl) d hcheck hroots

/-! ### Per-root facts as one nested conjunction

Core Lean 4.19.0 has no `List.Forall` (that name is Mathlib-only), so the
shared core-only replacement is `Toroidal.ListForall` in
`Toroidal/Util/ListForall.lean`.  For roots `[r₁, r₂]` it is definitionally
`NodeOK b r₁.listed 13 ∧ NodeOK b r₂.listed 13 ∧ True`, so Dots can supply
one nested conjunction of chunk facts directly. -/

/-- The per-root `NodeOK` facts as one nested conjunction, in the
`∀ r ∈ d.roots` form `anchorExcluded_of_peel` takes. -/
theorem nodeOK_of_forall {q : Nat} [NeZero q] (b : Word q) (d : PeelData q)
    (h : ListForall (fun r => NodeOK b r.listed 13) d.roots) :
    ∀ r ∈ d.roots, NodeOK b r.listed 13 :=
  listForall_iff.mp h

end Toroidal
