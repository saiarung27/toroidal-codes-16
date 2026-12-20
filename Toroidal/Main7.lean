import Toroidal.Interface
import Toroidal.Witness
import Toroidal.Gen.Q7

/-!
# Main theorem, q = 7 (local only, not in CI)

`maxMin7` joins the witness code in `Toroidal/Witness.lean`
(lower bound, by `decide +kernel`) with the reduction applied to the
generated anchor exclusions in `Toroidal/Gen/Q7.lean` (upper bound:
every anchor's lookup, chunks and orbit elimination checked
in the kernel).  No C++ is in the trusted path; the certificates are
data the Lean checkers recompute against.

This module is deliberately NOT imported by `Toroidal.lean`, so it is
outside the default Lake target and outside CI: Lake 4.19 defaults a
library's globs to `Glob.one` of its root, so a bare `lake build`
builds `Toroidal` and its transitive imports only (verified
2026-12-15 on a replica project whose unimported Main7/Q7 modules
were poisoned: the default build succeeded without them, an explicit
`+Toroidal.Main7` build failed).  The q = 7 generated sources are
generated locally and gitignored, not committed, so a fresh checkout
cannot build this file until they are regenerated.  The supported
route is `bash tools/q7/run.sh --jobs N`, which regenerates the
tree, checks its recorded sha256, builds, asserts the statement,
axioms and module count, and replays every module.

Core Lean only.
-/

namespace Toroidal

/-- The largest possible minimum squared distance of a 16-word code
in Z_7^4 is 12. -/
theorem maxMin7 : MaxMinIs 7 12 :=
  ⟨⟨c7, c7_isCode⟩, reduction 7 13 (by omega) Gen.Q7.excluded⟩

end Toroidal
