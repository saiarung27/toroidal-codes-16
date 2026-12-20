import Toroidal.Peel.Check

/-!
Worked `PeelData` examples for `q = 3, t = 3`.

`anchors 3 3` has two anchors, `(1,1,1,0)` and `(1,1,1,1)`; both are given.
The data was produced by directly evaluating the contract definitions
(common neighbourhood, stabilizer orbits in increasing `idx` order,
`listed` = neighbours of `z` in the current alive set) and is checked below
by the real `peelCheck` in the kernel.  It is an example of the format, not
a `NodeOK` proof on its own. The chunk facts for each root are also
needed before `anchorExcluded_of_peel` can be applied.
-/

namespace Toroidal

/-- Peel data for anchor `(1, 1, 1, 0)`: 4 root(s), removal order as listed. -/
def peelExample3a : PeelData 3 where
  roots :=
    [ { z := (0, 1, 2, 1)
        listed := 1766207443676881466949632
        orbit :=
          [ ((0, 1, 2, 1), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, false) }, reflected := false }),
            ((0, 1, 2, 2), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, true) }, reflected := false }),
            ((0, 2, 1, 1), { perm := { src := (0, 2, 1, 3), neg := (false, false, false, false) }, reflected := false }),
            ((0, 2, 1, 2), { perm := { src := (0, 2, 1, 3), neg := (false, false, false, true) }, reflected := false }),
            ((1, 0, 2, 1), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, true) }, reflected := true }),
            ((1, 0, 2, 2), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, false) }, reflected := true }),
            ((1, 2, 0, 1), { perm := { src := (0, 2, 1, 3), neg := (false, false, false, true) }, reflected := true }),
            ((1, 2, 0, 2), { perm := { src := (0, 2, 1, 3), neg := (false, false, false, false) }, reflected := true }),
            ((2, 0, 1, 1), { perm := { src := (1, 2, 0, 3), neg := (false, false, false, false) }, reflected := false }),
            ((2, 0, 1, 2), { perm := { src := (1, 2, 0, 3), neg := (false, false, false, true) }, reflected := false }),
            ((2, 1, 0, 1), { perm := { src := (1, 2, 0, 3), neg := (false, false, false, true) }, reflected := true }),
            ((2, 1, 0, 2), { perm := { src := (1, 2, 0, 3), neg := (false, false, false, false) }, reflected := true }) ] },
      { z := (0, 2, 2, 1)
        listed := 172370988310760477687808
        orbit :=
          [ ((0, 2, 2, 1), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, false) }, reflected := false }),
            ((0, 2, 2, 2), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, true) }, reflected := false }),
            ((1, 2, 2, 1), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, true) }, reflected := true }),
            ((1, 2, 2, 2), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, false) }, reflected := true }),
            ((2, 0, 2, 1), { perm := { src := (1, 0, 2, 3), neg := (false, false, false, false) }, reflected := false }),
            ((2, 0, 2, 2), { perm := { src := (1, 0, 2, 3), neg := (false, false, false, true) }, reflected := false }),
            ((2, 1, 2, 1), { perm := { src := (1, 0, 2, 3), neg := (false, false, false, true) }, reflected := true }),
            ((2, 1, 2, 2), { perm := { src := (1, 0, 2, 3), neg := (false, false, false, false) }, reflected := true }),
            ((2, 2, 0, 1), { perm := { src := (2, 0, 1, 3), neg := (false, false, false, false) }, reflected := false }),
            ((2, 2, 0, 2), { perm := { src := (2, 0, 1, 3), neg := (false, false, false, true) }, reflected := false }),
            ((2, 2, 1, 1), { perm := { src := (2, 0, 1, 3), neg := (false, false, false, true) }, reflected := true }),
            ((2, 2, 1, 2), { perm := { src := (2, 0, 1, 3), neg := (false, false, false, false) }, reflected := true }) ] },
      { z := (2, 2, 2, 0)
        listed := 0
        orbit :=
          [ ((2, 2, 2, 0), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, false) }, reflected := false }) ] },
      { z := (2, 2, 2, 1)
        listed := 0
        orbit :=
          [ ((2, 2, 2, 1), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, false) }, reflected := false }),
            ((2, 2, 2, 2), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, false) }, reflected := true }) ] } ]

/-- Peel data for anchor `(1, 1, 1, 1)`: 1 root(s), removal order as listed. -/
def peelExample3b : PeelData 3 where
  roots :=
    [ { z := (2, 2, 2, 2)
        listed := 0
        orbit :=
          [ ((2, 2, 2, 2), { perm := { src := (0, 1, 2, 3), neg := (false, false, false, false) }, reflected := false }) ] } ]

/-- The `(1,1,1,0)` example passes the real checker in the kernel. -/
theorem peelExample3a_check : peelCheck (1, 1, 1, 0) peelExample3a = true := by
  decide +kernel

/-- The `(1,1,1,1)` example passes the real checker in the kernel. -/
theorem peelExample3b_check : peelCheck (1, 1, 1, 1) peelExample3b = true := by
  decide +kernel

/-- Planted failure: one non-representative orbit point of the first root is
missing, so rejection must come from orbit closure, not from a missing `z`. -/
def peelExample3aBroken : PeelData 3 where
  roots :=
    match peelExample3a.roots with
    | r :: rs =>
        { r with orbit :=
            match r.orbit with
            | a :: _ :: rest => a :: rest
            | xs => xs } :: rs
    | [] => []

/-- The checker rejects the planted failure in the kernel. -/
theorem peelExample3aBroken_check :
    peelCheck (1, 1, 1, 0) peelExample3aBroken = false := by
  decide +kernel

end Toroidal
