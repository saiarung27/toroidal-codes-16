import Toroidal.Interface
/-!
# Adjacency tables (owner: Duet)

A generator writes one literal table per anchor `b`.  Everything downstream is
abstract over the lookup function: `LookupCorrect b find` says every word's entry is
`adjMask b x`, the chunk loops and their soundness proof take `find` itself, and
`tableCheck` below checks any `find` by `decide +kernel`.  Changing the storage
therefore never redoes a proof.

Two storages live here.  `AdjTable` is Duet's balanced binary search tree.
`MaskTree` plus `packedFind` is the measured winner of the 14 Dec optimization
gate (`Toroidal/Checker/Bench/logs/2026-12-14-optimization.md`): a perfect
binary tree, split by low bits, whose leaves pack a block of masks into one
`Nat`, extracted by one shift and one mask.  On q = 8 root 0 the block-of-8
table parsed in 33 s of CPU against the search tree's 91 s, and chunks ran
about 8% less CPU (block-of-16 chunks were a little faster again, at 59 s of
table parse; block size is a generator parameter).  One flat packed `Nat` for
the whole table did not finish parsing in 65 minutes, and blocks of 32 or
more also lost on literal parsing, which is superlinear in literal size.

`Correct` itself is a `∀ x : Word q` proposition, which core Lean cannot
`decide`, so it is never closed directly.  The decidable mechanism is
`tableCheck` below, closed once per anchor by `decide +kernel`, plus
`correct_of_tableCheck`.  `tableCheck` computes the anchor's allowed
differences once (`Checker.allowedDiffs`, the only place `etype` is
evaluated) and compares every entry with the mask of their translates
(`Checker.translatedMask_allowedDiffs`), instead of evaluating the
reference `adjMask` — `q^4` edge types — per entry.

Cost, honestly: this is measured only at q = 3, and the measurement is
a warning.  One q = 3 table (81 entries, 48 allowed differences, 3,888
entry-differences) took 4.0 s of wall time for the file, twice, against
0.37 s for the same imports alone, on a contended shared VM — about
3.6 s for the check, nearly all of it the entry folds; a `List.foldl`
step with `Fin` arithmetic is not a cheap kernel step.  The counts that
follow were checked in Lean by `decide +kernel`: the q = 8 anchor 4200
has 2,307 allowed differences and `anchors 8 20` has 40 anchors (their
allowed counts vary; 4200 is not typical).  That one q = 8 table is
therefore 9,449,472 entry-differences, 2,430 times the q = 3 fold work
before counting wider masks, and linear extrapolation from the q = 3
wall time is about 2.5 hours for that anchor on the same VM.  An
extrapolation is not a q = 8 measurement, and nobody should quote one
until an anchor has actually been run; but on this evidence the
mechanism as written is correct and too slow to use as-is for q = 8
tables, and the fix is a different kernel shape (digit rotations of
the whole mask by big-`Nat` operations, or at least recursor loops
over packed naturals — a quick unproved prototype of the latter ran
the q = 3 file in 2.0 s against 4.0 s, about 2x, which does not change
the conclusion), not a tuning pass.  What this file does establish is
the statement such a replacement must meet: one decidable check per
anchor, plus `correct_of_tableCheck`.
-/
namespace Toroidal.Checker

/-- Binary search tree keyed by word index. -/
inductive AdjTable where
  | nil
  | node (l : AdjTable) (key mask : Nat) (r : AdjTable)

namespace AdjTable

/-- Mask stored under `x`, or `0` if absent. Written with the recursor and the kernel-accelerated
`Nat.blt`/`Nat.beq` so that the kernel walks one level per comparison. -/
noncomputable def find (t : AdjTable) : Nat → Nat :=
  AdjTable.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ key mask _ fl fr x =>
      Bool.rec (Bool.rec (fr x) mask (Nat.beq x key)) (fl x) (Nat.blt x key)) t

/-- Every word's entry is its adjacency mask under `b`. -/
def Correct {q : Nat} [NeZero q] (b : Word q) (tbl : AdjTable) : Prop :=
  ∀ x : Word q, tbl.find (idx x) = adjMask b x

end AdjTable

/-- A lookup function is correct for anchor `b`: every word's entry is its
adjacency mask.  This, not any table type, is what soundness assumes.
Entries at indices that are no word's `idx` are unconstrained. -/
def LookupCorrect {q : Nat} [NeZero q] (b : Word q) (find : Nat → Nat) : Prop :=
  ∀ x : Word q, find (idx x) = adjMask b x

/-- Perfect binary tree of naturals, split by the low bit of the index at
each level: no keys, no comparisons beyond one bit test per level.  The
generator pads to a power of two. -/
inductive MaskTree where
  | leaf (m : Nat)
  | node (l r : MaskTree)

namespace MaskTree

noncomputable def find (t : MaskTree) : Nat → Nat :=
  MaskTree.rec (motive := fun _ => Nat → Nat) (fun m _ => m)
    (fun _ _ fl fr x =>
      Bool.rec (fl (Nat.shiftRight x 1)) (fr (Nat.shiftRight x 1))
        (Nat.beq (Nat.land x 1) 1)) t

end MaskTree

/-- Lookup in a tree of packed blocks.  Each leaf packs `2^s` masks of
`width` bits, first mask least significant; `low = 2^s - 1` and
`full = 2^width - 1`, both written as literals by the generator.
Correctness is not assumed from these parameters: `tableCheck` decides
the resulting lookup entry by entry, so wrong parameters only fail. -/
noncomputable def packedFind (t : MaskTree) (width s low full : Nat) (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight (t.find (Nat.shiftRight x s))
    (Nat.mul width (Nat.land x low))) full

/-- Every listed word's entry is the mask of `ds` translated by that word.
Taking `ds` as an argument is what lets one `allowedDiffs` computation
serve the whole table. -/
noncomputable def entriesCheck {q : Nat} (ds : List (Word q)) (find : Nat → Nat)
    (ws : List (Word q)) : Bool :=
  ws.all fun x => Nat.beq (find (idx x)) (translatedMask ds x)

/-- The decidable table check, once per anchor: allowed differences once,
then one translated-mask comparison per word. -/
noncomputable def tableCheck {q : Nat} [NeZero q] (b : Word q) (find : Nat → Nat) : Bool :=
  entriesCheck (allowedDiffs b) find (allWords q)

/-- A table that passes `tableCheck` is correct.  Generated anchor files
close `tableCheck b find = true` by `decide +kernel` and apply this. -/
theorem correct_of_tableCheck {q : Nat} [NeZero q] (b : Word q) (find : Nat → Nat)
    (h : tableCheck b find = true) : LookupCorrect b find := by
  intro x
  have hx := (List.all_eq_true.mp h) x (mem_allWords x)
  have hentry : find (idx x) = translatedMask (allowedDiffs b) x :=
    Nat.eq_of_beq_eq_true hx
  rw [hentry, translatedMask_allowedDiffs]

end Toroidal.Checker
