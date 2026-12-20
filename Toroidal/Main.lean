import Toroidal.Interface
import Toroidal.Witness
import Toroidal.Gen.Q3
import Toroidal.Gen.Q4
import Toroidal.Gen.Q5
import Toroidal.Gen.Q6
import Toroidal.Gen.Q8

/-!
# Main theorems, q = 3..6 and 8

Each `maxMin<q>` joins the witness code in `Toroidal/Witness.lean`
(lower bound, by `decide +kernel`) with the reduction applied to the
generated anchor exclusions in `Toroidal/Gen/Q<q>.lean` (upper bound:
every anchor's lookup, chunks and orbit elimination checked
in the kernel).  No C++ is in the trusted path; the certificates are
data the Lean checkers recompute against.

q = 7 is not here: its sources are generated locally and gitignored
(not committed), `maxMin7` lives in `Toroidal/Main7.lean`, which
`Toroidal.lean` does not import, so q = 7 is outside the default
Lake target and CI.  The full q = 7 build and kernel replay were
run in December 2026 and replayed twice in the kernel, the second
time under a stricter checker on 18 and 19 December (19,380 modules,
0 replay failures each time; see `lean/q7-2026-12-16/RESULT.md`).
Reproduce it with
`bash tools/q7/run.sh --jobs N`, which regenerates the tree,
checks its recorded sha256, builds, asserts the statement, axioms
and module count, and replays every module.
q = 8 anchors are split modules (Base, chunk
groups, peel groups, assembly), with a kernel-checked packed table
only on the three chunk-heavy anchors; see tools/gen/generate.py.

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

/-- The largest possible minimum squared distance of a 16-word code
in Z_8^4 is 19. -/
theorem maxMin8 : MaxMinIs 8 19 :=
  ⟨⟨c8, c8_isCode⟩, reduction 8 20 (by omega) Gen.Q8.excluded⟩

end Toroidal

-- Printed on every build, so the axiom list is in the build log.
#print axioms Toroidal.maxMin8
