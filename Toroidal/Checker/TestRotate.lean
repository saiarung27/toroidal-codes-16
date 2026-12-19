import Toroidal.Checker.Rotate

/-!
# Rotation regression at q = 3, including planted failures

The real parameters and base mask for anchor `(1,1,1,0)` pass, the
rotation lookup is `LookupCorrect`, and the hybrid entry check
accepts the rotation itself.  Planted failures, each rejected in the
kernel: a base mask with one bit flipped, a digit pattern with one
bit flipped, a full mask with one bit flipped, and a stored lookup
whose entry 0 is wrong.  Nothing about a generator literal is
trusted, and these are the checks that say so.
-/

namespace Toroidal.Checker.TestRotate
open Toroidal.Checker

/-- Rotation parameters, q = 3 (the generated literals). -/
def params3 : RotateParams where
  full := 0x1ffffffffffffffffffff
  pat1 := 0x49249249249249249249
  patQ := 0x70381c0e070381c0e07
  patQ2 := 0x7fc0000ff80001ff
  patQ3 := 0x7ffffff

/-- Anchor `(1,1,1,0)`, word index 39. -/
abbrev anchor3 : Word 3 := (1, 1, 1, 0)

/-- Its base adjacency mask of zero. -/
def base3 : Nat := 0x1feff6c3fdfed86c36000

theorem params3_check : paramsCheck 3 params3 = true := by decide +kernel

theorem base3_check : baseCheck anchor3 base3 = true := by decide +kernel

theorem rotation3_correct : LookupCorrect anchor3 (rotateFind 3 params3 base3) :=
  correct_of_baseCheck params3_check base3_check

theorem entries3_check :
    rotateEntriesCheck 3 params3 base3 (rotateFind 3 params3 base3) = true := by
  decide +kernel

/-- Planted: one flipped base bit. -/
theorem wrong_base : baseCheck anchor3 (Nat.xor base3 1) = false := by decide +kernel

/-- Planted: one flipped pattern bit. -/
theorem wrong_pattern :
    paramsCheck 3 { params3 with pat1 := Nat.xor params3.pat1 1 } = false := by
  decide +kernel

/-- Planted: one flipped full-mask bit. -/
theorem wrong_full :
    paramsCheck 3 { params3 with full := Nat.xor params3.full 1 } = false := by
  decide +kernel

/-- Planted: a stored lookup right everywhere except entry 0. -/
theorem wrong_entry :
    rotateEntriesCheck 3 params3 base3
      (fun i => if Nat.beq i 0 then Nat.xor base3 1 else rotateFind 3 params3 base3 i)
      = false := by
  decide +kernel

end Toroidal.Checker.TestRotate
