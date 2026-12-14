import Std
namespace Torus
abbrev Region := Nat → Prop
abbrev Graph := Nat → Nat → Prop

def Complete (E : Graph) (A : Region) (c : List Nat) : Prop :=
  c.Nodup ∧ (∀ x ∈ c, A x) ∧ ∀ x ∈ c, ∀ y ∈ c, x ≠ y → E x y

def Excludes (E : Graph) (A : Region) (k : Nat) : Prop :=
  ∀ c, Complete E A c → c.length < k

private theorem pigeon {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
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

theorem color {E : Graph} {A : Region} {m : Nat} (f : Nat → Nat)
    (bound : ∀ x, A x → f x < m)
    (good : ∀ x y, A x → A y → E x y → f x ≠ f y) :
    Excludes E A (m+1) := by
  intro c h
  obtain ⟨nd,inside,edges⟩ := h
  have hm : (c.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (R := Ne) (fun {x y} hx hy ne =>
      good x y (inside x hx) (inside y hy) (edges x hx y hy ne)) nd
  have hs : c.map f ⊆ List.range m := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (bound x (inside x hx))
  have le := pigeon hm hs
  simp only [List.length_map, List.length_range] at le
  omega

theorem removePoint {E : Graph} {A B : Region} {k z : Nat}
    (cover : ∀ y, A y → y ≠ z → E z y → B y) (child : Excludes E B k)
    (c : List Nat) (hc : Complete E A c) (hz : z ∈ c) : c.length < k+1 := by
  obtain ⟨nd,inside,edges⟩ := hc
  have sub (y) (hy : y ∈ c.erase z) := List.mem_of_mem_erase hy
  have small := child (c.erase z) ⟨nd.erase z, by
    intro y hy
    have ne : z ≠ y := by intro e; subst y; exact nd.not_mem_erase hy
    exact cover y (inside y (sub y hy)) (Ne.symm ne) (edges z hz y (sub y hy) ne),
    fun x hx y hy => edges x (sub x hx) y (sub y hy)⟩
  rw [List.length_erase_of_mem hz] at small
  omega

theorem branch {E : Graph} {A : Region} {k : Nat} (z : Nat)
    (child : Excludes E (fun y => A y ∧ y ≠ z ∧ E z y) k)
    (rest : Excludes E (fun y => A y ∧ y ≠ z) (k+1)) : Excludes E A (k+1) := by
  intro c hc
  by_cases hz : z ∈ c
  · exact removePoint (z := z) (fun y a ne e => ⟨a,ne,e⟩) child c hc hz
  · exact rest c ⟨hc.1,fun y hy => ⟨hc.2.1 y hy,by intro e; subst y; exact hz hy⟩,hc.2.2⟩

-- Every point in the removed orbit admits a clique-preserving map to z.
theorem eliminate {E : Graph} {A B orbit : Region} {k z : Nat}
    (image : ∀ x, orbit x → ∃ f : Nat → Nat, f x = z ∧
      ∀ c, Complete E A c → Complete E A (c.map f))
    (cover : ∀ y, A y → y ≠ z → E z y → B y) (child : Excludes E B k)
    (rest : Excludes E (fun x => A x ∧ ¬orbit x) (k+1)) : Excludes E A (k+1) := by
  intro c hc
  by_cases h : ∃ x ∈ c, orbit x
  · obtain ⟨x,hx,ox⟩ := h
    obtain ⟨f,hf,pres⟩ := image x ox
    have mem : z ∈ c.map f := List.mem_map.mpr ⟨x,hx,hf⟩
    simpa using removePoint cover child (c.map f) (pres c hc) mem
  · exact rest c ⟨hc.1,fun x hx => ⟨hc.2.1 x hx, fun ox => h ⟨x,hx,ox⟩⟩,hc.2.2⟩

#print axioms color
#print axioms branch
#print axioms eliminate
end Torus
