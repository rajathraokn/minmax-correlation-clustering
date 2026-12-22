import LeanChecker
open Lean

/- Replay all local constants against a single imported Mathlib environment.
The serial per-file compilation has already checked each declared import.
The only accepted project artifacts here are regular, non-module .oleans. -/
#eval show IO Unit from do
  let some list ← IO.getEnv "POLYLOG_MODULES"
    | throw (IO.userError "missing module list")
  let names := (list.splitOn " ").map String.toName
  let mut upstream : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for name in names do
    let path ← findOLean name
    let parts ← readModuleDataParts #[path]
    let some (data, _) := parts[0]? | throw (IO.userError s!"no data for {name}")
    if ← (OLeanLevel.server.adjustFileName path).pathExists then
      throw (IO.userError s!"use per-module replay for split data in {name}")
    for dep in data.imports do
      if !names.contains dep.module then
        if (`Polylog).isPrefixOf dep.module then
          throw (IO.userError s!"missing local module {dep.module}")
        if !upstream.any (fun d => d.module == dep.module) then
          upstream := upstream.push dep
    for n in data.constNames, ci in data.constants do
      if constants.contains n then
        throw (IO.userError s!"duplicate declaration {n}")
      constants := constants.insert n ci
    IO.println s!"loaded {name} ({data.constants.size} constants)"
  if constants.isEmpty then throw (IO.userError "empty local environment")
  Lean.withImportModules upstream {} fun env => do
    for (name, _) in constants do
      if env.contains name then
        throw (IO.userError s!"local constant already loaded {name}")
    discard <| env.toKernelEnv.replay constants
    IO.println s!"replayed {constants.size} local constants from {names.length} modules"
