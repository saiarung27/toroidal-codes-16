import Lean.Replay
import Lean.Environment

/-!
# Kernel replay of one module's own declarations

Usage: `LEAN_PATH=<build dir> lean --run tools/q7/Replay.lean Module.Name`

Reads the module's `.olean` data WITHOUT importing the module,
imports only its recorded imports, and sends only its own
declarations to the kernel with `Lean.Environment.replay` (the core
mechanism behind lean4checker; Lean 4.19.0 ships no lean4checker
binary).  Constructors and recursors are checked identical to the
ones the kernel generates from the inductives.  Exits nonzero if the
kernel rejects anything, the olean is missing or malformed, or an
import is missing.

Failure modes, considered first:

* Importing the module itself would trust its olean; only its
  imports are imported, and its own constants enter the environment
  solely through the kernel.
* `Environment.replay` silently skips unsafe and partial constants.
  Every compiled definition also carries unsafe `_cstage1/2` and
  `_unsafe_rec` compiler auxiliaries, so "fail on any unsafe" would fail every
  real module.  This tool counts the compiler auxiliaries, prints
  the count, and FAILS on any other unsafe/partial declaration.
  That is sound: a kernel-checked declaration that referenced a
  skipped auxiliary would be rejected for the unknown constant, so
  nothing green here rests on a skipped declaration.
* A module with no own declarations replays trivially and says so
  (count 0), rather than looking like a checked module.
* The olean is found through `LEAN_PATH` exactly as Lean finds
  imports, so the replay checks the same file a build would load.
-/

open Lean

def main (args : List String) : IO UInt32 := do
  let [modStr] := args | do
    IO.eprintln "usage: Replay.lean Module.Name"
    return 2
  let mod := modStr.toName
  let path ← findOLean mod
  let (data, _region) ← readModuleData path
  let env ← importModules data.imports {}
  let mut consts : Std.HashMap Name ConstantInfo := {}
  let mut aux := 0
  let mut bad := 0
  for ci in data.constants do
    if ci.isUnsafe || ci.isPartial then
      if (ci.name.toString.splitOn "._cstage").length > 1 ||
          (ci.name.toString.splitOn "._unsafe_rec").length > 1 then
        aux := aux + 1
      else
        bad := bad + 1
        IO.eprintln s!"unsafe/partial declaration, not replayable: {ci.name}"
    consts := consts.insert ci.name ci
  if bad > 0 then
    IO.eprintln s!"REPLAY FAIL {modStr}: {bad} unsafe/partial declaration(s)"
    return 1
  let _ ← env.replay consts
  IO.println s!"REPLAY OK {modStr} declarations={data.constants.size} compiler_aux={aux} imports={data.imports.size}"
  return 0
