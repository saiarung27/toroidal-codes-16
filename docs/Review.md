# Prepublication review

## What a reviewer should try to break

1. Read Definition 2 and Table 2 in the cited preprint. Check that no algebraic constraint on the code was assumed. Recalculate the two witnesses directly from the PDF.
2. Try a closest pair with a tied but different type, a coordinate equal to half the circumference, and a code whose minimum strictly exceeds the threshold. Check that no case disappears.
3. Trace how each checker treats a second word in the third point's orbit. Verify the invariant set in the elimination argument, especially after deleting earlier orbits.
4. Inspect both parsers for missing roots, repeated labels, premature termination, branch depth and omitted neighbors. Test on modified copies. Identify shared assumptions between the implementations.
5. Rebuild the proofs. Confirm the number of roots, the two tree sizes and the percentage in the note. Record the commit, compiler, commands and failures. Read the Lean statements before relying on a clean build.
6. Search the literature for either exact value under other metric names. An example with the right minimum establishes only the lower bound.

## Status

On 14 December 2026 all local checks and regeneration passed. A second implementation written by the same assistant is not external peer review, and a title search cannot establish priority. No claim of priority or peer review is made.

Since then the upper bounds have been proved in Lean for q = 3 to 8. The q = 7 proof, 19,380 modules, was replayed in the kernel and replayed again under a stricter checker rule, with no failures either time. An external review on 18 December 2026 found the result likely correct. It did not independently replay the full q = 7 proof, and its limits are recorded in `lean/q7-2026-12-16/RESULT.md`. The source paper still showed only v1 at the last check, with both cells blank. A bounded check on 19 December 2026 found no other published determination of either value. That check cannot rule out unpublished work.

The work was done with AI assistance, described in the paper and the README. The author has reviewed the statements and is responsible for the claims.
