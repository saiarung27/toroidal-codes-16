import Toroidal.Checker.Example343
/-!
# Negative tests for `checkChunk` (owner: Duet)

Each test alters one valid example chunk from `Example343.lean` and shows by `decide +kernel`
that the checker rejects it. The tight positive cases show that the alterations, not something
else, cause the rejections.
-/
namespace Toroidal.Checker.Test343
open Toroidal.Checker Toroidal.Checker.Example343

/-- Root 0's leaf uses 6 classes, so it proves `k = 7` ... -/
theorem six_classes_ok : checkChunk tbl39.find root0.V 7 root0.toks [] = true := by decide +kernel

/-- ... but a colouring with `k` classes instead of `k - 1` is rejected. -/
theorem k_classes_rejected : checkChunk tbl39.find root0.V 6 root0.toks [] = false := by decide +kernel

/-- A branch on a word outside `V` (here word 35, the branch word of `cutParent`, removed from
the mask) is rejected. -/
theorem branch_outside_rejected :
    checkChunk tbl39.find (Nat.xor cutParent.V (Nat.shiftLeft 1 35)) 13 cutParent.toks cutParent.refs
      = false := by decide +kernel

/-- A `REF` whose mask differs from the recomputed child mask is rejected. -/
theorem ref_mask_rejected :
    checkChunk tbl39.find cutParent.V 13 cutParent.toks [(Nat.xor cutChild.V 1, 12)] = false := by
  decide +kernel

/-- A `REF` whose size differs from `k - 1` is rejected. -/
theorem ref_size_rejected :
    checkChunk tbl39.find cutParent.V 13 cutParent.toks [(cutChild.V, 13)] = false := by
  decide +kernel

/-- A `REF` index past the end of `refs` is rejected. -/
theorem ref_missing_rejected :
    checkChunk tbl39.find cutParent.V 13 cutParent.toks [] = false := by decide +kernel

/-- Truncated tokens: `cutChild` without its final `END`. -/
theorem truncated_rejected :
    checkChunk tbl39.find cutChild.V 12 (pack 128 [371, 588, 612, 596, 467, 620, 187, 523, 627]) []
      = false := by decide +kernel

/-- The same stream with its `END` passes, so the truncation is what fails. -/
theorem untruncated_ok :
    checkChunk tbl39.find cutChild.V 12 (pack 128 [371, 588, 612, 596, 467, 620, 187, 523, 627, 5]) []
      = true := by decide +kernel

/-- Trailing tokens after the root node are rejected. -/
theorem trailing_rejected :
    checkChunk tbl39.find cutChild.V 12 (pack 128 [371, 588, 612, 596, 467, 620, 187, 523, 627, 5, 5])
      [] = false := by decide +kernel

/-- A class that is not independent is rejected: `PUT` of word 35 into the first class of
`cutChild`, whose first member 46 (token 371) is adjacent to 35. -/
theorem dependent_class_rejected :
    checkChunk tbl39.find cutParent.V 12 (pack 128 [371, tok tagPUT 35, 5]) [] = false := by
  decide +kernel

/-- Classes that do not cover the remaining set are rejected (the last class is dropped). -/
theorem uncovered_rejected :
    checkChunk tbl39.find cutChild.V 12 (pack 128 [371, 588, 612, 596, 467, 620, 187, 523, 5]) []
      = false := by decide +kernel

/-- A reserved tag is rejected. -/
theorem reserved_tag_rejected :
    checkChunk tbl39.find 0 1 (pack 128 [tok 6 0]) [] = false := by decide +kernel

/-- `k = 0` is rejected even for the empty set. -/
theorem k_zero_rejected : checkChunk tbl39.find 0 0 (pack 128 [5]) [] = false := by decide +kernel

end Toroidal.Checker.Test343
