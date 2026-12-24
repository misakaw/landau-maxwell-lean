import Landau

/-! Read-only inspection of the kernel's constant bodies. No pre-computed
axiom lists are consulted. This script is not imported by the proof.
The counts for a single target include references in types, in proof
terms and in inductive packages. They only count local declarations.
The final traversal continues into Lean and Mathlib. -/

open Lean in
set_option maxHeartbeats 800000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let kernel := env.toKernelEnv
  let mut owner : NameMap Name := {}
  let mut project : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`Landau).isPrefixOf mod then continue
    for ci in data.constants do
      let n := ci.name
      let some checked := kernel.find? n | throwError "Missing project declaration {n}"
      unless ci == checked && ci.type == checked.type && ci.value? true == checked.value? true do
        throwError "Kernel and module records differ for {n}"
      -- Common generated theorems are assigned to their first module.
      if owner.contains n then
        unless ci.isTheorem do throwError "Non-theorem duplicate {n}"
        continue
      owner := owner.insert n mod
      project := project.push n
  unless project.size > 0 do throwError "No project constants found"
  let roots := #[``Landau.Paper.no_wait, ``Landau.Paper.comparison, ``Landau.Paper.optimal_factor,
      ``Landau.Paper.well_posed, ``Landau.Paper.infinite_start, ``Landau.Paper.entropy_law,
      ``Landau.Plane.appendix_table, ``Landau.Velocity.Atom.Cloud.stochastic_limits,
      ``Landau.Velocity.supremum_bounds]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  -- Shared direct-reference cache for local constants only.
  let mut localDeps : NameMap (Array Name) := {}
  for root in roots.push Name.anonymous do
    let full := root.isAnonymous
    let mut todo := if full then project else #[root]
    let mut visited : NameSet := {}
    let mut modules : NameSet := {}
    let mut axs : NameSet := {}
    let mut nlocal : Nat := 0
    let mut total : Nat := 0
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if visited.contains n then continue
      let origin := owner.find? n
      if !full && origin.isNone then continue
      visited := visited.insert n
      total := total + 1
      if let some m := origin then
        modules := modules.insert m
        nlocal := nlocal + 1
      let some ci := kernel.find? n | throwError "Missing kernel constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial constant {n}"
      if let .axiomInfo _ := ci then
        unless allowed.contains n do throwError "Unapproved axiom {n}"
        axs := axs.insert n
      if let some deps := localDeps.find? n then
        todo := todo ++ deps
        continue
      let mut deps := ci.type.getUsedConstants
      if let some val := ci.value? (allowOpaque := true) then
        deps := deps ++ val.getUsedConstants
      match ci with
      | .inductInfo i => deps := deps ++ i.all.toArray ++ i.ctors.toArray
      | .ctorInfo c => deps := deps.push c.induct
      | .recInfo r =>
        deps := deps ++ r.all.toArray
        for rule in r.rules do
          deps := (deps.push rule.ctor) ++ rule.rhs.getUsedConstants
      | _ => pure ()
      if origin.isSome then localDeps := localDeps.insert n deps
      todo := todo ++ deps
    unless nlocal > 0 do throwError "Missing project root {root}"
    if full then
      unless nlocal == project.size do throwError "Project declaration count mismatch"
      logInfo m!"All {nlocal} project declarations reach {total} kernel constants (including themselves)."
      logInfo m!"Axioms found by tracing bodies: {axs.toArray.qsort Name.lt}"
    else
      let count := modules.toArray.size
      logInfo m!"{root} uses {nlocal} project declarations from {count} project modules."
      if root == ``Landau.Paper.no_wait then
        for linked in #[`Landau.HighVelocity, `Landau.FourierEdges, `Landau.PlaneCertificate,
            `Landau.Recovery, `Landau.StochasticResults, `Landau.AppendixTable] do
          logInfo m!"  Reference to {linked}: {modules.contains linked}"
