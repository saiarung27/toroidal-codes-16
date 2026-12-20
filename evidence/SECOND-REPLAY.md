# A second check of the toroidal upper bounds

First written 14 December 2026, updated 19 December 2026. The original README describes the problem, the two witnesses, the main proof and the literature limitations. This supplement adds a second verifier for the same unmodified proof files. It is not external peer review, and no claim of priority is made.

From this directory, on Linux with a C++17 compiler and Python 3, run

    sh independent.sh
    python3 omission.py

The first command builds peel.cpp and replays the eleven proofs. The second removes a full case and then clears a leaf's candidate list in two temporary copies of a small calibration proof. Both malformed proofs still have a valid tree format. Both must fail the coverage check. Run bash check.sh separately for the original verifier and witness checks.

## What changes mathematically

The first verifier computes the least possible third-point key and reproduces the exact candidate set for each representative. The second verifier never computes that key. It asks whether the supplied proofs *themselves* allow every possible third point to be excluded.

As in the main proof, fix the least edge type h of a hypothetical code, ordered by increasing squared distance and then decreasing canonical word number. Normalize its endpoints to 0,b. Define two words to be adjacent when their edge type is at least h. Let A be the common neighborhood of 0,b. A solution requires a clique of size 14 in A for dimension four, or 2 for dimension two.

For a certificate root z, the verifier first proves that the listed set B has no clique of size 13 (respectively 1). This check uses global word numbers, an iterative stack of live bit sets and independent color classes. Each branch removes its word from the current set, then descends on the remaining neighbors. When the node ends, each color class accumulates a mask of all neighbors of previously selected members. Only unblocked members may join that class. Every remaining word must be colored with fewer colors than the required clique size.

Now keep A invariant under the signed coordinate permutations fixing b and the reflection x ↦ b−x. Initially this holds because these transformations preserve edge types and the unordered anchor pair. If z belongs to A and **every remaining neighbor of z in A belongs to B**, then no required clique in A can contain z. Otherwise deleting z from the clique would contradict the verified statement for B. Every image of z under the anchor symmetries can be ruled out at once, because applying the inverse symmetry brings a clique back to one containing z. Remove this entire orbit from A. The remaining set is still invariant.

Repeat in any successful order. Stalling with a nonempty A is a failure. Emptying A for every possible least edge type proves impossibility. This argument does not require the supplied lists to be minimal, sorted, or constructed according to a particular third-point rule. A missing neighbor is harmless only if the verifier has already eliminated it or it was never eligible.

## Scope

The second replay checks the same underlying certificate, with a different coverage argument and implementation. Both verifiers share the metric, least-edge reduction and basic clique reasoning. The simpler direct search in the original bundle removes the least-edge tie rule as a cross-check. The Lean proofs in `Toroidal/Main.lean` and `Toroidal/Main7.lean` are the primary upper-bound proofs. This replay is a cross-check on the same certificates. No independent human referee is claimed. The AI assistance behind the work is described in the README in this directory, and the author is responsible for the claims. The source papers' arXiv histories and the OpenAlex citing-works filter were checked again on December 14. No new published determination was located. The earlier citation-index limitations remain.

## Replay transcript

```text
PASS 3 4 3 edge_types=2 third_points=28 roots=5 nodes=5
PASS 4 4 5 edge_types=9 third_points=274 roots=49 nodes=102
PASS 5 4 7 edge_types=7 third_points=634 roots=85 nodes=117
PASS 6 4 13 edge_types=18 third_points=1229 roots=206 nodes=206
PASS 4 2 5 edge_types=2 third_points=0 roots=0 nodes=0
PASS 5 2 6 edge_types=1 third_points=0 roots=0 nodes=0
PASS 6 2 10 edge_types=3 third_points=0 roots=0 nodes=0
PASS 7 2 11 edge_types=2 third_points=0 roots=0 nodes=0
PASS 8 2 18 edge_types=4 third_points=0 roots=0 nodes=0
PASS 7 4 13 edge_types=18 third_points=6407 roots=1040 nodes=3990476
PASS 8 4 20 edge_types=40 third_points=12126 roots=2026 nodes=30105
delete one full orbit record REJECT missing orbit or cyclic omission
erase all candidates at one leaf REJECT missing orbit or cyclic omission
```
