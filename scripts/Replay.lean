/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lean.CoreM
import Lean.AddDecl
import Lean.Util.FoldConsts

/-!
# Kernel replay of the final theorems

Run with `lake env lean --run scripts/Replay.lean` after `lake build`.

The replay machinery below is Lean core's `Lean/Replay.lean` from Lean v4.20.1 with three
changes: the `prelude` keyword is dropped, it lives in the namespace `Lean.MinMaxReplay`,
and it replays into a `Kernel.Environment` instead of an elaborator `Environment`.

`main` imports Mathlib and, separately, the module holding the final theorems. It collects
every constant reachable from the roots `astra_runtime`, `astra_minmax`, `astra_eventual`
and `outputBits_injective` (types, definition bodies and proofs, inductive types with their
constructors and recursors). It rejects unsafe or partial constants and any axiom other
than `propext`, `Classical.choice` and `Quot.sound` among all reachable constants, Mathlib's
included. It then sends every collected constant that is declared above Mathlib to the
kernel, on top of Mathlib's environment, and checks that the four roots come out as
kernel-checked theorems.

A constant counts as Mathlib's when the module that declares it is one of the modules that
`import Mathlib` loads (Mathlib and its dependencies: Batteries, Aesop, Qq, ProofWidgets,
Plausible, ImportGraph, LeanSearchClient, Lean, Init, Std, Lake and so on). The decision
uses the declaring module, not the constant's name, so a constant of this release cannot
pass as Mathlib's by borrowing a Mathlib name.

With the argument `--all`
(`lake env lean --run scripts/Replay.lean --all`), it replays every safe declaration of
every module above Mathlib, not only those the roots depend on. It skips unsafe and partial
declarations, and fails unless every skipped declaration is an auxiliary definition that
the compiler generated (a name component `_cstage1`, `_cstage2`, `_unsafe_rec`,
`_elambda_<i>` or `_spec_<i>`); these are code-generation artefacts, not part of any proof.

Mathlib's own declarations are taken from its `.olean` files and are not re-checked here.
-/

namespace Lean.MinMaxReplay

namespace Replay

structure Context where
  newConstants : Std.HashMap Name ConstantInfo

structure State where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

abbrev M := ReaderT Context <| StateRefT State IO

/-- Check if a `Name` still needs processing. If so, move it from `remaining` to `pending`. -/
def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

/-- Use the current `Environment` to throw a `Kernel.Exception`. -/
def throwKernelException (ex : Kernel.Exception) : M Unit := do
  throw <| .userError <| (← ex.toMessageData {} |>.toString)

/-- Add a declaration, possibly throwing a `Kernel.Exception`. -/
def addDecl (d : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 d (cancelTk? := none) with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throwKernelException ex

mutual
/--
Check if a `Name` still needs to be processed (i.e. is in `remaining`).

If so, recursively replay any constants it refers to,
to ensure we add declarations in the right order.

The construct the `Declaration` from its stored `ConstantInfo`,
and add it to the environment.
-/
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    -- Check that this name is still pending: a mutual block may have taken care of it.
    if (← get).pending.contains name then
      match ci with
      | .defnInfo   info =>
        addDecl (Declaration.defnDecl   info)
      | .thmInfo    info =>
        addDecl (Declaration.thmDecl    info)
      | .axiomInfo  info =>
        addDecl (Declaration.axiomDecl  info)
      | .opaqueInfo info =>
        addDecl (Declaration.opaqueDecl info)
      | .inductInfo info =>
        let lparams := info.levelParams
        let nparams := info.numParams
        let all ← info.all.mapM fun n => do pure <| ((← read).newConstants[n]!)
        for o in all do
          modify fun s =>
            { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do
            pure ((← read).newConstants[n]!))
        -- Make sure we are really finished with the constructors.
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name
            type := ci.type
            ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        addDecl (Declaration.inductDecl lparams nparams types false)
      -- We postpone checking constructors,
      -- and at the end make sure they are identical
      -- to the constructors generated when we replay the inductives.
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      -- Similarly we postpone checking recursors.
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        addDecl (Declaration.quotDecl)
      modify fun s => { s with pending := s.pending.erase name }

/-- Replay a set of constants one at a time. -/
partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n

end

/--
Check that all postponed constructors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

/--
Check that all postponed recursors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

end Replay

open Replay

/--
"Replay" some constants into an `Environment`, sending them to the kernel for checking.

Throws a `IO.userError` if the kernel rejects a constant,
or if there are malformed recursors or constructors for inductive types.
-/
def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Kernel.Environment) : IO Kernel.Environment := do
  let mut remaining : NameSet := ∅
  for (n, ci) in newConstants.toList do
    -- We skip unsafe constants, and also partial constants.
    -- Later we may want to handle partial constants.
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := { newConstants }) do
      for n in remaining do
        replayConstant n
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env

end Lean.MinMaxReplay

open Lean

/-- The final theorems, and the lemma that the output encoding is injective. -/
def roots : List Name :=
  [`CorrelationClustering.Astra.Exec.Bits.Radial.Device.astra_runtime,
   `CorrelationClustering.Astra.Exec.Bits.Radial.Device.astra_minmax,
   `CorrelationClustering.Astra.Exec.Bits.Radial.Device.astra_eventual,
   `CorrelationClustering.Astra.Exec.Bits.Radial.Device.outputBits_injective]

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Names of the auxiliary definitions that Lean's compiler generates (`_cstage1`,
`_cstage2`, `_unsafe_rec`, `_elambda_<i>`, `_spec_<i>`). -/
def isCompilerAux : Name → Bool
  | .str p s => s == "_cstage1" || s == "_cstage2" || s == "_unsafe_rec" ||
      "_elambda_".isPrefixOf s || "_spec_".isPrefixOf s || isCompilerAux p
  | .num p _ => isCompilerAux p
  | .anonymous => false

def main (args : List String) : IO UInt32 := do
  let all := args.contains "--all"
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib}] {}
  let env ← importModules #[{module := `MinMaxCorrelationClustering.Eventual}] {}
  -- The modules that `import Mathlib` loads: Mathlib and its dependencies.
  let baseModules : NameSet := base.header.moduleNames.foldl (·.insert ·) {}
  -- Whether a constant of `env` is declared in one of those modules.
  let isBase (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => baseModules.contains env.header.moduleNames[idx.toNat]!
    | none => false
  -- Everything reachable from the roots, Mathlib included.
  let mut pending := roots
  let mut reached : Std.HashMap Name ConstantInfo := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if reached.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"missing constant {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"unsafe or partial dependency {n}")
    if let .axiomInfo _ := ci then
      unless allowedAxioms.contains n do throw (IO.userError s!"unexpected axiom {n}")
      axioms := axioms.push n
    reached := reached.insert n ci
    for m in ci.getUsedConstantsAsSet do
      unless reached.contains m do pending := m :: pending
    if let .inductInfo i := ci then pending := i.all ++ i.ctors ++ pending
    if let .ctorInfo c := ci then pending := c.induct :: pending
    if let .recInfo r := ci then pending := r.all ++ pending
    if let .quotInfo _ := ci then pending := [`Eq, `Eq.refl] ++ pending
  -- The part above Mathlib, decided by the declaring module.
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut modules : NameSet := {}
  for (n, ci) in reached.toList do
    unless isBase n do
      fresh := fresh.insert n ci
      if let some idx := env.getModuleIdxFor? n then
        modules := modules.insert env.header.moduleNames[idx.toNat]!
  IO.println s!"{reached.size} constants reachable from the roots; {fresh.size} of them are declared above Mathlib, in {modules.size} modules."
  IO.println s!"Axioms reached: {axioms.qsort (·.toString < ·.toString)}"
  if all then
    let mut count := 0
    let mut skipped := 0
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if !baseModules.contains mod then
        count := count + 1
        for ci in data.constants do
          if ci.isUnsafe || ci.isPartial then
            unless isCompilerAux ci.name do
              throw <| IO.userError s!"unsafe or partial declaration {ci.name}"
            skipped := skipped + 1
          else
            if let .axiomInfo _ := ci then
              throw <| IO.userError s!"unexpected axiom {ci.name}"
            fresh := fresh.insert ci.name ci
    IO.println s!"--all: replaying {fresh.size} safe declarations from {count} modules above Mathlib ({skipped} compiler-generated unsafe or partial auxiliary declarations skipped)."
  else
    IO.println s!"Replaying {fresh.size} constants into the kernel on top of Mathlib."
  let checked ← MinMaxReplay.replay fresh base.toKernelEnv
  for n in roots do
    if isBase n || base.contains n || !(checked.find? n matches some (.thmInfo _)) then
      throw <| IO.userError s!"theorem {n} missing after replay"
    IO.println s!"Kernel replay passed for {n}"
  return 0
