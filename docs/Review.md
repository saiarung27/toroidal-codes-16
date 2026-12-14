# Prepublication review

## What a reviewer should try to break

1. Read Definition 2 and Table 2 in the cited preprint. Check that no algebraic constraint on the code was assumed. Recalculate the two witnesses directly from the PDF.
2. Try a closest pair with a tied but different type, a coordinate equal to half the circumference, and a code whose minimum strictly exceeds the threshold. Check that no case disappears.
3. Trace how each checker treats a second word in the third point's orbit. Verify the invariant set in the elimination argument, especially after deleting earlier orbits.
4. Inspect both parsers for missing roots, repeated labels, premature termination, branch depth and omitted neighbors. Test on modified copies. Identify shared assumptions between the implementations.
5. Rebuild the proofs. Confirm the number of roots, the two tree sizes and the percentage in the note. Record the commit, compiler, commands and failures. Read the Lean statements before relying on a clean build.
6. Search the literature for either exact value under other metric names. An example with the right minimum establishes only the lower bound.

## Status on 14 December 2026

All local checks and regeneration passed. The GitHub Actions run is a separate record. A second implementation written by the same assistant is not external peer review. The author will arrange Claude review separately.

The [source paper](https://arxiv.org/abs/2606.13008) still showed v1. The later November paper was withdrawn and the available December citing paper did not give either optimum. A repeat [OpenAlex query including the extended index](https://api.openalex.org/works?filter=cites:W7164584853&include_xpac=true) returned only the December work. Semantic Scholar previously returned 429 and was not retried. The [dated log](../evidence/README.md) details the remaining limits. A title search cannot establish priority.
