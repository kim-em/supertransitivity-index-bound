module
import Lean

/-! Check every declaration in the library, including private helpers.
Run with `lake env lean --run AuditAll.lean` after building the library. -/
open Lean

private def rootModule := `SpectralBounds

private def projectNames (imports : Array Import) : IO (Array Name) := do
  let env ← importModules imports {} (level := .private) (loadExts := false)
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if rootModule.isPrefixOf mod then
      names := names ++ data.constNames
  return names

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := #[{module := rootModule : Import}]
  let names ← projectNames imports
  if names.isEmpty then throw <| IO.userError "No declarations found"
  let deps ← CollectAxioms.handleRequest
    {imports, searchPath := (← searchPathRef.get).toArray, consts := names} {}
  unless deps.size == names.size do throw <| IO.userError "Incomplete audit"
  for name in names, axioms in deps do
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"{name} depends on {ax}"
  IO.println s!"Checked {names.size} declarations in {rootModule}."
