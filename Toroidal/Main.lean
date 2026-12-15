import Toroidal.Interface
import Toroidal.Witness
import Toroidal.Gen.Q3
import Toroidal.Gen.Q4
import Toroidal.Gen.Q5
import Toroidal.Gen.Q6

/-!
# Main theorems, q = 3..6

Each `maxMin<q>` joins the witness code in `Toroidal/Witness.lean`
(lower bound, by `decide +kernel`) with the reduction applied to the
generated anchor exclusions in `Toroidal/Gen/Q<q>.lean` (upper bound:
every anchor's rotation lookup, chunks and orbit elimination checked
in the kernel).  No C++ is in the trusted path; the certificates are
data the Lean checkers recompute against.

q = 7 and q = 8 are not here: q = 8 generation is a later decision
(chunk layout and peel cost measured first), q = 7 is gated.

Core Lean only.
-/

namespace Toroidal

/-- The largest possible minimum squared distance of a 16-word code
in Z_3^4 is 2. -/
theorem maxMin3 : MaxMinIs 3 2 :=
  ⟨⟨c3, c3_isCode⟩, reduction 3 3 (by omega) Gen.Q3.excluded⟩

/-- The largest possible minimum squared distance of a 16-word code
in Z_4^4 is 4. -/
theorem maxMin4 : MaxMinIs 4 4 :=
  ⟨⟨c4, c4_isCode⟩, reduction 4 5 (by omega) Gen.Q4.excluded⟩

/-- The largest possible minimum squared distance of a 16-word code
in Z_5^4 is 6. -/
theorem maxMin5 : MaxMinIs 5 6 :=
  ⟨⟨c5, c5_isCode⟩, reduction 5 7 (by omega) Gen.Q5.excluded⟩

/-- The largest possible minimum squared distance of a 16-word code
in Z_6^4 is 12. -/
theorem maxMin6 : MaxMinIs 6 12 :=
  ⟨⟨c6, c6_isCode⟩, reduction 6 13 (by omega) Gen.Q6.excluded⟩

end Toroidal
