import Toroidal.Peel.Check

/-!
Soundness of orbit elimination.  Core Lean only.

Day 0 status: final statement, `sorry` proof.  Not proved.

Statement-shape note: the plan writes the root hypothesis with
`List.Forall`, which does not exist in core Lean 4.19.0 (it is a
Batteries/Mathlib name), and `Toroidal.Peel` is core-only.  The hypothesis
below is the same content in core form: one Bool check plus one
`NodeOK b r.listed 13` fact per root.

Proof route (Day 1): induction over the roots, generalising the alive mask.
Each step is the abstract `eliminate` argument already proved in
`formal/Rules.lean`, transported from `Nat` vertices to words: a 14-clique
meeting the removed orbit at `x` is sent by the checked witness to a
14-clique through `z`; its other 13 points are neighbours of `z` in the
current alive set, hence in `listed`, contradicting `NodeOK b listed 13`.
Adjacency facts come only from `adjMask_spec`; symmetry facts only from
`Toroidal.Theory.Isometry`.
-/

namespace Toroidal

/-- A checked peel certificate, plus one `NodeOK` fact per root, excludes
the anchor. -/
theorem anchorExcluded_of_peel {q : Nat} [NeZero q] (b : Word q) (d : PeelData q)
    (hcheck : peelCheck b d = true)
    (hroots : ∀ r ∈ d.roots, NodeOK b r.listed 13) : AnchorExcluded b := by
  sorry

end Toroidal
