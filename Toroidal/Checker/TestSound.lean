import Toroidal.Checker.Sound
import Toroidal.Checker.Example343

/-!
# The proof lane, end to end at q = 3, plus a planted false claim

* `tbl39` passes `tableCheck` in the kernel, so `correct_of_tableCheck`
  gives `LookupCorrect` for a real generated table.  This is the only
  table timing that exists: 81 entries, 48 allowed differences.  See
  `Table.lean` for why no q = 8 time is quoted from it.
* A real root chunk and the cut `REF` pair from `Example343` go through
  `checkChunk_sound` to `NodeOK` facts, the `REF` one with its child fact
  as the `ListForall` nested conjunction.
* The planted false claim is semantic, not malformed tokens: nine words
  that really are pairwise adjacent under anchor 1110 (proved below by
  `decide +kernel`, so `NodeOK` at `k = 9` for their mask is false).
  The tight chunk that proves the true `k = 10` is rejected at `k = 9`,
  and so is the eight-class forgery that puts two adjacent words in one
  class.  Soundness is what says no other token stream can do better.
-/

namespace Toroidal.Checker.TestSound
open Toroidal.Checker Toroidal.Checker.Example343

/-- Anchor 1110, word index 39. -/
abbrev b39 : Word 3 := (1, 1, 1, 0)

theorem tbl39_check : tableCheck b39 tbl39.find = true := by decide +kernel

theorem tbl39_correct : LookupCorrect b39 tbl39.find :=
  correct_of_tableCheck b39 tbl39.find tbl39_check

/-- A wrong table is rejected: `tbl40` is anchor 1111's table. -/
theorem tbl40_not_b39 : tableCheck b39 tbl40.find = false := by decide +kernel

/-- Root 0 of `evidence/3-4-3.proof`, as a `NodeOK` fact. -/
theorem root0_nodeOK : NodeOK b39 root0.V 13 :=
  checkChunk_sound b39 tbl39.find tbl39_correct root0.V 13 root0.toks [] root0_ok trivial

theorem cutChild_nodeOK : NodeOK b39 cutChild.V 12 :=
  checkChunk_sound b39 tbl39.find tbl39_correct cutChild.V 12 cutChild.toks []
    cutChild_ok trivial

/-- The same root through a `REF` to its cut child. -/
theorem cutParent_nodeOK : NodeOK b39 cutParent.V 13 :=
  checkChunk_sound b39 tbl39.find tbl39_correct cutParent.V 13 cutParent.toks
    cutParent.refs cutParent_ok ⟨cutChild_nodeOK, trivial⟩

/-! ### Planted false claim -/

/-- Nine pairwise adjacent words under anchor 1110, indices
0, 13, 26, 32, 42, 46, 61, 65, 75. -/
def clique9 : List (Word 3) :=
  [(0,0,0,0), (0,1,1,1), (0,2,2,2), (1,0,1,2), (1,1,2,0),
   (1,2,0,1), (2,0,2,1), (2,1,0,2), (2,2,1,0)]

/-- Their mask. -/
abbrev clique9Mask : Nat := 0x8022000440104002001

theorem clique9_pairwise : clique9.Pairwise (Adj b39) :=
  (by decide +kernel : clique9.Pairwise
    (fun x y => atLeast (etype (zeroW 3) b39) (etype x y) = true))

/-- The claim really is false: the mask holds a 9-clique. -/
theorem clique9_not_nodeOK : ¬ NodeOK b39 clique9Mask 9 := by
  intro h
  have hlt := h clique9 (by decide +kernel)
    (by decide +kernel : ∀ x ∈ clique9, Nat.testBit clique9Mask (idx x) = true)
    clique9_pairwise
  simp [clique9] at hlt

/-- One class per clique word: the tight true chunk, `k = 10`. -/
abbrev clique9Toks : Tokens :=
  pack 128 [tok tagNEW 0, tok tagNEW 13, tok tagNEW 26, tok tagNEW 32, tok tagNEW 42,
    tok tagNEW 46, tok tagNEW 61, tok tagNEW 65, tok tagNEW 75, 5]

theorem clique9_tight_ok :
    checkChunk tbl39.find clique9Mask 10 clique9Toks [] = true := by decide +kernel

/-- The same chunk claiming the false `k = 9` is rejected. -/
theorem clique9_false_rejected :
    checkChunk tbl39.find clique9Mask 9 clique9Toks [] = false := by decide +kernel

/-- Eight classes, by putting word 13 in word 0's class — they are
adjacent, so the independence check rejects it. -/
theorem clique9_forged_class_rejected :
    checkChunk tbl39.find clique9Mask 9
      (pack 128 [tok tagNEW 0, tok tagPUT 13, tok tagNEW 26, tok tagNEW 32, tok tagNEW 42,
        tok tagNEW 46, tok tagNEW 61, tok tagNEW 65, tok tagNEW 75, 5]) [] = false := by
  decide +kernel

/-- Branching does not rescue the false claim either: branch on word 0,
then colour its eight neighbours one per class (the child would need
`k = 8` with eight classes). -/
theorem clique9_forged_branch_rejected :
    checkChunk tbl39.find clique9Mask 9
      (pack 128 [tok tagBR 0, tok tagNEW 13, tok tagNEW 26, tok tagNEW 32, tok tagNEW 42,
        tok tagNEW 46, tok tagNEW 61, tok tagNEW 65, tok tagNEW 75, 5, 5]) [] = false := by
  decide +kernel


/-! ### The packed representation, same anchor

Blocks of 8 masks of 81 bits, padded to 128 entries.  The same
`tableCheck` and the same soundness theorem apply unchanged. -/

noncomputable def tbl39Packed : MaskTree :=
  (.node (.node (.node (.node (.leaf 0xbfdfc5b7fbf8b45a2d006ff7e36dfefc6c361b003bfdf61f7fbec361b0c01eff7d17dfefa2d168a00fbfdf0df7fbe1b0d86007eff6d8fdfedb0d86c003fbfdb47f7fb68b45a001feff6c3fdfed86c36000) (.leaf 0xd80036ff0dbfdfe1b7f8b4002dbf8b6ff7f16dfc6c001b6fc6dbfdf8db7ec30030fbec3eff7d87dfa28028befa2fbfdf45f7e180186fbe1beff7c37ddb0006c7edb1fbfdb63f768005a3fb68feff6d1fd)) (.node (.leaf 0xfbe1bef860061bef86fbfedb1fb6c001b1fb6c7effb68feda00168feda3fbfed87fb6000d87fb61fe7fbfc361b0d801feff0ddfefe2d168b4017fbf8b77fbf1b0d86c00dfefc6ddfefb0d86c30077fbec3) (.leaf 0x0))) (.node (.node (.leaf 0x61f7fbec3eff7c00c361d17dfefa2fbfde00a2d170df7fbe1beff70061b0cd8fdfedb1fbfd801b0d8b47f7fb68feff40168b46c3fdfed87fbfc00d86c1fe1b7fbfc36ff0d800377f16dfefe2dbf8b4002d) (.leaf 0xd86c36ff7f86dfeff)) (.node (.leaf 0xb45a001fdfeda3fbfdb46c36000ff7fb61feff6c036ff7f800361b0dbfdfe2dbfdfc002d168b6ff7f1b6ff7e001b0d86dbfdfb0fbfdf0030d86c3eff7e8beff78028b45a2fbfdf86fbfdc0186c361beff7) (.leaf 0x0)))) (.node (.node (.node (.leaf 0xdf8db7fbf1b6fc6c001b77d87dfefb0fbec30030fdf45f7fbe8befa28028bf7c37dfef86fbe180186fdb63f7fb6c7edb0006c7f6d1fdfeda3fb68005a3fdb0ff7fb61fed800360ff7f86dfeff0d86c3600) (.leaf 0xb45a2dbfdfc5b7fbf8006c361b6ff7e36dfefc00c361b0fbfdf61f7fbe00a2d168beff7d17dfef0061b0d86fbfdf0df7fb801b0d86c7eff6d8fdfec0168b45a3fbfdb47f7fa00d86c361feff6c3fdfe)) (.node (.leaf 0x6c7eff6006c361b1fbfdda3fbfd005a2d168feff761feff00361b0d87fbfcff0dbfc36000dbfc36ffbf8b6fe2d000b6fe2dbfefc6dbf1b0006dbf1b6ffbec3efb0c00c3efb0fbfefa2fbe8a00a2fbe8bef) (.leaf 0x0))) (.node (.node (.leaf 0xf7fbe8b45a2803dfefa2fdfef86c361801f7fbe1bf7fb6c361b000fdfedb1fdfeda2d168007f7fb68ff7fb61b0d8003fdfed806dfeff0dbfdfe000d86c5b7fbf8b6ff7f000b45a36dfefc6dbfdf8006c36) (.leaf 0x0)) (.node (.leaf 0xd800361fed87fbfdb0ff06c36007fbfc36ff7f86c5a2d005fefe2dbfdfc5a361b0037fbf1b6ff7e3661b0c01dfefb0fbfdf61d168a00f7fbe8beff7d170d86007dfef86fbfdf0cd86c003f7fb6c7eff6d8) (.leaf 0x0)))))

theorem tbl39Packed_check :
    tableCheck b39 (packedFind tbl39Packed 81 3 7 0x1ffffffffffffffffffff) = true := by decide +kernel

theorem root0_nodeOK_packed : NodeOK b39 root0.V 13 :=
  checkChunk_sound b39 _ (correct_of_tableCheck b39 _ tbl39Packed_check)
    root0.V 13 root0.toks []
    (by decide +kernel :
      checkChunk (packedFind tbl39Packed 81 3 7 0x1ffffffffffffffffffff) root0.V 13 root0.toks [] = true)
    trivial

end Toroidal.Checker.TestSound
