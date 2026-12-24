import LeanExport.Basic

/-! Export all constants of both local libraries, including private declarations.
The side file records the exact components of each Lean name. The NDJSON stream
on stdout is produced by Lean's standard exporter, including all dependencies. -/

open Lean

private def encodeName (n : Name) : Json :=
  Json.arr <| n.components.toArray.map fun c => match c with
    | .str _ s => Json.str s
    | .num _ i => toJson i
    | .anonymous => Json.null

private def category : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "types"
  | .ctorInfo _ => "ctors"
  | .recInfo _ => "recs"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw <| IO.userError "Expected a new inventory file path"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `SemanticAudit.Verified}] {}
  let mut names := #[]
  let mut seen : NameMap ConstantInfo := {}
  let mut inventory : Array Json := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`Landau).isPrefixOf mod && !(`SemanticAudit).isPrefixOf mod then continue
    let mut decls : Array Json := #[]
    for ci in data.constants do
      let n := ci.name
      if let some prev := seen.find? n then
        unless ci.isTheorem && prev == ci && prev.type == ci.type &&
            prev.value? true == ci.value? true do
          throw <| IO.userError s!"Conflicting declarations for {n}"
        continue
      if ci.isUnsafe || ci.isPartial || category ci == "axiom" then
        throw <| IO.userError s!"Invalid export root {n}"
      names := names.push n
      seen := seen.insert n ci
      decls := decls.push (.arr #[encodeName n, .str (category ci)])
    inventory := inventory.push (.arr #[.str mod.toString, .arr decls])
  if names.isEmpty then throw <| IO.userError "No project declarations found"
  IO.FS.writeFile manifest ((Json.arr inventory).compress ++ "\n")
  IO.eprintln s!"Exporting {names.size} declarations in {inventory.size} project modules"
  LeanExport.dumpEnv env (some names.toList)
