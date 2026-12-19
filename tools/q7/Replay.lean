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
  Compiled code carries compiler auxiliaries.  Enumerating every
  skipped name in the committed q = 7 replay logs (35,631 names,
  2026-12-18) gives exactly three endings: `_cstage1`/`_cstage2`
  code-generation stages, `_spec_<n>` specialization placeholders
  under an `._at.` component (unsafe axioms standing for a
  specialized copy, e.g. `List.foldl._at.Foo.bar._spec_1`), and
  `_unsafe_rec` recursion implementations.  This tool accepts an
  unsafe/partial declaration only when its LAST name component is
  one of those (`knownCompilerAux` below; `_spec_<n>` additionally
  requires an `._at.` component), and prints every skipped name.
  Everything else fails, including any user-level unsafe axiom:
  `unsafe axiom Foo._x : False` compiles in Lean 4.19.0 (an earlier
  version of this tool wrongly claimed the frontend forbids
  leading-underscore components; it does not, as the 2026-12-18
  review showed) and is rejected here.  A user `partial def`
  becomes a safe opaque constant plus a partial `_unsafe_rec`, so
  own opaque constants fail too (this project has none; checked
  2026-12-16).  Own safe axioms fail.  Any own constant referring
  to `sorryAx`, `Lean.ofReduceBool`, or `Lean.ofReduceNat` fails,
  so `sorry` and `native_decide` cannot hide in a module whose
  neighbours are clean; every module in the closure is replayed,
  so direct references cover the closure outside Lean's own core
  library.

  The name allowlist is hygiene, not the soundness argument: a
  determined author could spell a declaration with a known suffix.
  Soundness rests on skipped constants never entering the replay
  environment (only the module's imports are imported), so a
  kernel-checked declaration that referenced a skipped auxiliary
  would be rejected for the unknown constant.  Nothing green here
  rests on a skipped declaration; the allowlist additionally keeps
  user-authored unsafe/partial/axiom/opaque declarations out of
  the audited tree unless they impersonate a compiler auxiliary,
  in which case they still cannot be referenced by anything the
  kernel checks.
* A module with no own declarations replays trivially and says so
  (count 0), rather than looking like a checked module.
* The olean is found through `LEAN_PATH` exactly as Lean finds
  imports, so the replay checks the same file a build would load.
-/

open Lean

/-- Name components, outermost first. -/
def components : Name → List String
  | .str p s => components p ++ [s]
  | .num p n => components p ++ [toString n]
  | .anonymous => []

/-- `_spec_<digits>`, the specialization-placeholder ending. -/
def isSpecSuffix (s : String) : Bool :=
  s.startsWith "_spec_" && s.length > 6 &&
    (s.drop 6).all Char.isDigit

/-- Exactly the compiler-auxiliary endings seen in the q = 7 logs:
last component `_cstage1`, `_cstage2`, or `_unsafe_rec`, or
`_spec_<n>` under an `._at.` component.  Anything else, in
particular a user unsafe axiom such as `Foo._x`, is not known
compiler output and fails. -/
def knownCompilerAux (n : Name) : Bool :=
  match components n with
  | [] => false
  | cs =>
    let last := cs.getLast!
    last == "_cstage1" || last == "_cstage2" || last == "_unsafe_rec" ||
      (isSpecSuffix last && cs.contains "_at")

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
      else if !knownCompilerAux ci.name then
        bad := bad + 1
        IO.eprintln s!"own unsafe axiom, not a compiler specialization: {ci.name}"
    | .opaqueInfo _ =>
      bad := bad + 1
      IO.eprintln s!"own opaque constant (partial def or opaque): {ci.name}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then
      if knownCompilerAux ci.name then
        aux := ci.name.toString :: aux
      else
        bad := bad + 1
        IO.eprintln s!"unsafe/partial declaration, not a known compiler auxiliary: {ci.name}"
    consts := consts.insert ci.name ci
  if bad > 0 then
    IO.eprintln s!"REPLAY FAIL {modStr}: {bad} forbidden declaration(s)"
    return 1
  let _ ← env.replay consts
  let skipped := String.intercalate "," (aux.mergeSort (· < ·))
  IO.println s!"REPLAY OK {modStr} declarations={data.constants.size} compiler_aux={aux.length} imports={data.imports.size} skipped=[{skipped}]"
  return 0
