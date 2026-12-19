import Toroidal.Checker.Format
import Toroidal.Checker.Table
/-!
# The chunk checker (owner: Duet)

`checkChunk find V k toks refs` reads the token stream of `Format.lean` and returns `true`
only if it proves `NodeOK b V k` (`Sound.lean`), given that `find` is a correct adjacency lookup for `b`
(`Checker.LookupCorrect`; the loops are abstract over the table representation, so
soundness does not depend on how masks are stored) and every
entry of `refs` holds.

Everything is written for the kernel, which evaluates `decide +kernel` by reduction:
* loops are `Nat.rec` on a fuel argument with a function-valued motive, not compiled
  structural recursion (measured 4x faster: about 12 µs instead of 49 µs per trivial step);
* every `Nat` operation is a direct call to a GMP-accelerated primitive (`Nat.land`, `Nat.lor`,
  `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.beq`, `Nat.blt`);
* branching is `Bool.rec` on such a primitive, never `if` with a `Decidable` instance;
* the token reader is in continuation-passing style, so no tuples are built per token.

These definitions are `noncomputable` only because the code generator does not compile
recursors; the kernel reduces them normally.
-/
namespace Toroidal.Checker

/-- Read the next token code from the stream `(cur, rest)` and pass it with the remaining
stream to `k`. Code `0` means the stream is exhausted; no valid token is `0`. -/
@[reducible] noncomputable def readK {α : Sort u} (cur : Nat) (rest : List Nat) (k : Nat → Nat → List Nat → α) : α :=
  Bool.rec (motive := fun _ => α)
    (k (Nat.land cur 65535) (Nat.shiftRight cur 16) rest)
    (List.rec (motive := fun _ => α) (k 0 0 [])
      (fun blk rest' _ => k (Nat.land blk 65535) (Nat.shiftRight blk 16) rest') rest)
    (Nat.beq cur 0)

/-- `refs[j] = (V, k)`, with `false` when `j` is out of range. -/
noncomputable def refIs (refs : List (Nat × Nat)) (j V k : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun r _ ih j => Nat.rec (motive := fun _ => Bool)
      (Bool.rec false (Nat.beq r.2 k) (Nat.beq r.1 V)) (fun j' _ => ih j') j) refs j

/-- Membership of bit `x` in `m`. -/
@[reducible] noncomputable def bit (m x : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m x) 1) 1

/-- Result of a loop: the remaining stream, or failure. -/
abbrev Res := Option (Nat × List Nat)

/-- Leaf loop. `R` is what remains of the node's mask and `k` its target. State: `cnt` classes
opened so far, `acc` the current class, `cov` the union of the closed classes. -/
noncomputable def leafLoop (find : Nat → Nat) (R k : Nat) (fuel : Nat) :
    Nat → Nat → Nat → Nat → List Nat → Res :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List Nat → Res)
    (fun _ _ _ _ _ => none)
    (fun _ loop cnt acc cov cur rest =>
      readK cur rest fun c cur rest =>
        Bool.rec
          (Bool.rec
            (Bool.rec none
              -- END: at most k-1 classes, and together they cover R
              (Bool.rec none (some (cur, rest))
                (Bool.rec false (Nat.beq (Nat.land R (Nat.lor cov acc)) R) (Nat.blt cnt k)))
              (Nat.beq (Nat.land c 7) 5))
            -- NEW x: open a class {x}
            (loop (cnt + 1) (Nat.shiftLeft 1 (Nat.shiftRight c 3)) (Nat.lor cov acc) cur rest)
            (Nat.beq (Nat.land c 7) 3))
          -- PUT x: x has no neighbour in the current class
          (Bool.rec none
            (loop cnt (Nat.lor acc (Nat.shiftLeft 1 (Nat.shiftRight c 3))) cov cur rest)
            (Nat.beq (Nat.land (find (Nat.shiftRight c 3)) acc) 0))
          (Nat.beq (Nat.land c 7) 4))
    fuel

/-- Node loop: `V` is the active mask with the earlier branches removed, `k` the target. -/
noncomputable def nodeLoop (find : Nat → Nat) (refs : List (Nat × Nat)) (lf : Nat) (fuel : Nat) :
    Nat → Nat → Nat → List Nat → Res :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → Res)
    (fun _ _ _ _ => none)
    (fun _ loop V k cur rest =>
      Nat.rec (motive := fun _ => Res) none
        (fun k' _ =>
          readK cur rest fun c cur1 rest1 =>
            Bool.rec
              (Bool.rec
                (Bool.rec none
                  -- END with no classes: nothing may remain
                  (Bool.rec none (some (cur1, rest1)) (Nat.beq V 0))
                  (Nat.beq (Nat.land c 7) 5))
                -- NEW x: the leaf starts with its first class {x}
                (leafLoop find V k lf 1 (Nat.shiftLeft 1 (Nat.shiftRight c 3)) 0 cur1 rest1)
                (Nat.beq (Nat.land c 7) 3))
              -- BR x
              (Bool.rec none
                (readK cur1 rest1 fun c2 cur2 rest2 =>
                  Bool.rec
                    -- the child is inline
                    (Option.rec none (fun p => loop (Nat.xor V (Nat.shiftLeft 1 (Nat.shiftRight c 3))) k p.1 p.2)
                      (loop (Nat.land (Nat.xor V (Nat.shiftLeft 1 (Nat.shiftRight c 3)))
                          (find (Nat.shiftRight c 3))) k' cur1 rest1))
                    -- REF j
                    (Bool.rec none (loop (Nat.xor V (Nat.shiftLeft 1 (Nat.shiftRight c 3))) k cur2 rest2)
                      (refIs refs (Nat.shiftRight c2 3)
                        (Nat.land (Nat.xor V (Nat.shiftLeft 1 (Nat.shiftRight c 3)))
                          (find (Nat.shiftRight c 3))) k'))
                    (Nat.beq (Nat.land c2 7) 2))
                (bit V (Nat.shiftRight c 3)))
              (Nat.beq (Nat.land c 7) 1))
        k)
    fuel

/-- Fuel for both loops. Each loop step consumes a token, so any bound on the token count
works; a block packs at most `2^20` tokens here (generators use `blockTokens`). Too little
fuel can only make the check fail, never succeed wrongly. -/
noncomputable def fuel (toks : Tokens) : Nat := Nat.mul 1048576 (Nat.succ toks.length)

/-- The end of a chunk: the loop succeeded and the whole stream was consumed.

Factored out of `checkChunk` for the soundness proof, at a cost of one
delta step per chunk.  With the `Option.rec` inline, any proof that
cases on the loop result sends the kernel into deep recursion when it
rechecks the proof term: reducing a recursor application forces its
major premise, here `nodeLoop` at `fuel toks`, whose fuel multiplication
is abstract and unfolds a million deep.  Behind this definition the
kernel compares `finish (nodeLoop ...)` by its head and never forces
the loop. -/
noncomputable def finish (o : Res) : Bool :=
  Option.rec false (fun p => Bool.rec false (List.isEmpty p.2) (Nat.beq p.1 0)) o

/-- The chunk checker: the whole stream must be consumed. -/
noncomputable def checkChunk (find : Nat → Nat) (V k : Nat) (toks : Tokens)
    (refs : List (Nat × Nat)) : Bool :=
  finish (nodeLoop find refs (fuel toks) (fuel toks) V k 0 toks)

end Toroidal.Checker
