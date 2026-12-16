import Lean.Replay
import Lean.Environment
import Lean.Util.FoldConsts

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
  Compiled code always carries such compiler auxiliaries: `_cstage1/2`
  code-generation stages, `_unsafe_rec` recursion implementations,
  `_closed_N` closed terms, and specialization placeholders such as
  `List.foldl._at.Foo.bar._spec_1` (an unsafe axiom standing for the
  specialized copy of `List.foldl` at `Foo.bar`, with its own
  `_cstage2` definition).  An earlier version of this tool allowed
  only `_cstage`/`_unsafe_rec` substrings and so failed the real
  q = 7 audit on `_spec` declarations in `Checker.Bits`/`Checker.Adj`
  (2026-12-16).  Substring lists are the wrong mechanism: the next
  compiler auxiliary breaks them again.

  The mechanism Lean itself provides is `Name.isInternal`: the
  frontend does not allow user declarations to have any name
  component starting with `_` (Lean 4.19.0 `Lean/Data/Name.lean`).
  The one user-reachable internal component is `_private`, so this
  tool accepts an unsafe/partial declaration only when some other
  component starts with `_` (`compilerInternal` below), and prints
  every skipped name.  A user `unsafe def`, private or not, has no
  such component and fails.  A user `partial def` becomes a safe
  opaque constant plus a partial `_unsafe_rec`, so own opaque
  constants fail too (this project has none; checked 2026-12-16).
  Own safe axioms fail.  Any own constant referring to `sorryAx`,
  `Lean.ofReduceBool`, or `Lean.ofReduceNat` fails, so `sorry` and
  `native_decide` cannot hide in a module whose neighbours are clean;
  every module in the closure is replayed, so direct references
  cover the closure outside Lean's own core library.

  Soundness does not rest on the name policy alone: skipped constants
  never enter the replay environment (only the module's imports are
  imported), so a kernel-checked declaration that referenced a
  skipped auxiliary would be rejected for the unknown constant.
  Nothing green here rests on a skipped declaration; the policy
  above additionally keeps user-authored unsafe/partial/axiom/opaque
  declarations out of the audited tree.
* A module with no own declarations replays trivially and says so
  (count 0), rather than looking like a checked module.
* The olean is found through `LEAN_PATH` exactly as Lean finds
  imports, so the replay checks the same file a build would load.
-/

open Lean

/-- Some name component starts with `_`, other than `_private`.
The frontend forbids such components in user declarations
(`Name.isInternal`), and `_private` alone marks a private user
declaration, so this is exactly "compiler/elaborator generated". -/
def compilerInternal : Name → Bool
  | .str p s => (s.startsWith "_" && s != "_private") || compilerInternal p
  | .num p _ => compilerInternal p
  | .anonymous => false

/-- Axioms that admit unproved or compiler-trusted facts. -/
def forbiddenRefs : List Name := [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat]

def main (args : List String) : IO UInt32 := do
  let [modStr] := args | do
    IO.eprintln "usage: Replay.lean Module.Name"
    return 2
  let mod := modStr.toName
  let path ← findOLean mod
  let (data, _region) ← readModuleData path
  let env ← importModules data.imports {}
  let mut consts : Std.HashMap Name ConstantInfo := {}
  let mut aux : List String := []
  let mut bad := 0
  for ci in data.constants do
    let used := ci.getUsedConstantsAsSet
    for f in forbiddenRefs do
      if used.contains f then
        bad := bad + 1
        IO.eprintln s!"forbidden reference {f} in {ci.name}"
    match ci with
    | .axiomInfo v =>
      if !v.isUnsafe then
        bad := bad + 1
        IO.eprintln s!"own safe axiom: {ci.name}"
    | .opaqueInfo _ =>
      bad := bad + 1
      IO.eprintln s!"own opaque constant (partial def or opaque): {ci.name}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then
      if compilerInternal ci.name then
        aux := ci.name.toString :: aux
      else
        bad := bad + 1
        IO.eprintln s!"unsafe/partial declaration, not compiler-generated: {ci.name}"
    consts := consts.insert ci.name ci
  if bad > 0 then
    IO.eprintln s!"REPLAY FAIL {modStr}: {bad} forbidden declaration(s)"
    return 1
  let _ ← env.replay consts
  let skipped := String.intercalate "," (aux.mergeSort (· < ·))
  IO.println s!"REPLAY OK {modStr} declarations={data.constants.size} compiler_aux={aux.length} imports={data.imports.size} skipped=[{skipped}]"
  return 0
