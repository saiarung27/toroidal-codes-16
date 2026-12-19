import Toroidal.Contract
/-!
# Chunk token format (owner: Duet)

A *chunk* claims `NodeOK b V k` for a literal mask `V` and a literal `k`. Its data is a token
stream that follows the C++ certificate preorder (`evidence/verify.cpp`), with two changes:
a child may be a reference to another chunk, and each leaf lists its colour classes.

## Tokens

A token is a 16-bit code `c = 8 * payload + tag`, with `tag ∈ {1,2,3,4,5}`, so `c ≠ 0`:

| tag | name      | payload               | meaning                                                  |
|-----|-----------|-----------------------|----------------------------------------------------------|
| 1   | `BR x`    | word index `x = idx w`| branch on `x`; the child node follows                    |
| 2   | `REF j`   | position `j` in refs  | the child is chunk `refs[j]`, which must be `(V', k-1)`  |
| 3   | `NEW x`   | word index `x`        | open a new colour class whose first member is `x`        |
| 4   | `PUT x`   | word index `x`        | add `x` to the current colour class                      |
| 5   | `END`     | `0`                   | end of the node                                          |

Tags `0`, `6` and `7` are reserved; the checker rejects them. Payloads are below `2^13`, so
word indices up to `8191` fit (q ≤ 9).

Grammar (preorder, exactly the C++ order of branches):

```
node  := (BR x child)* leaf
child := REF j | node
leaf  := END | NEW x (PUT y | NEW y)* END
```

Meaning, at a node with active mask `V` and target `k ≥ 1`:
* `BR x` requires `x ∈ V`. Then `V := V \ {x}`, and the child must prove
  `NodeOK b (V ∩ adj x) (k-1)` (computed after removing `x`, as in `verify.cpp`).
* The leaf lists at most `k-1` classes that together cover what is left of `V`. Each class must be
  independent (each member is non-adjacent to the earlier members of its class) and the
  classes must cover every remaining vertex. Classes may list the vertices in any order;
  the generator uses the C++ first-fit classes in the inherited vertex order.
* A node with `k = 0` is rejected, as in `verify.cpp` ("branch completed a forbidden clique").
* A leaf with no classes (`END` directly after the branches) requires the remaining mask to be
  empty.

Nothing else is trusted: masks of children are recomputed from the adjacency table, membership
of every branch word is checked, and the order of `NEW`/`PUT` only has to give independent
classes. A `NEW x` or `PUT x` on a word outside the remaining set is allowed and harmless.

## Packing

`Tokens` is a list of natural numbers, each packing up to `blockTokens` tokens in base
`2^16`, first token least significant. Since no token is `0`, a block is exhausted exactly
when it reaches `0`. The whole stream must be consumed: trailing tokens are rejected.

Generated files write every block as a hexadecimal literal (one block per line). This keeps
elaboration linear: 50,000 tokens elaborate in about 0.6 s, whereas a plain `List Nat` literal
of that length overflows the elaborator's stack.

## References

`refs : List (Nat × Nat)` lists the statements `(V', k')` of the chunks that this chunk uses as
children, in any order; `REF j` points at entry `j` (from 0). The checker recomputes the child
mask and compares it to the entry, so the soundness theorem only needs
`List.Forall (fun r => NodeOK b r.1 r.2) refs`.
-/
namespace Toroidal.Checker

/-- Packed token stream. -/
abbrev Tokens := List Nat

/-- Tokens per packed block written by generators (any block size is accepted). -/
def blockTokens : Nat := 128

def tagBR  : Nat := 1
def tagREF : Nat := 2
def tagNEW : Nat := 3
def tagPUT : Nat := 4
def tagEND : Nat := 5

/-- Token code. -/
def tok (tag payload : Nat) : Nat := 8 * payload + tag

/-- Pack token codes into blocks of up to `n` tokens, first token least significant.
Used for small hand-written tests; generators pack in Python. -/
def pack (n : Nat) (codes : List Nat) : Tokens :=
  go codes.length codes 0 0
where
  /-- `fuel` bounds the recursion; `blk` holds `cnt` tokens, the latest most significant. -/
  go : Nat → List Nat → Nat → Nat → Tokens
    | _, [], blk, cnt => if cnt = 0 then [] else [blk]
    | 0, _ :: _, _, _ => []
    | f + 1, c :: cs, blk, cnt =>
      if cnt + 1 = n then (blk + c * 65536 ^ cnt) :: go f cs 0 0
      else go f cs (blk + c * 65536 ^ cnt) (cnt + 1)

/-- Everything a generator emits for one chunk, besides its table. -/
structure Chunk where
  /-- the active mask, `idx`-indexed -/
  V : Nat
  /-- the clique size excluded -/
  k : Nat
  toks : Tokens
  /-- statements of the chunks referenced by `REF j` -/
  refs : List (Nat × Nat)

end Toroidal.Checker
