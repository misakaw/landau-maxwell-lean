import Landau

/-! Display the main theorem statements from the compiled library. -/

#check Landau.Paper.no_wait
#check Landau.Paper.comparison
#check Landau.Paper.optimal_factor
#check Landau.Velocity.JQHL.sharp_exponent
#check Landau.Velocity.Atom.Cloud.stochastic_limits
#check Landau.Velocity.supremum_bounds

/-! The following list also supplies the entry points for a portable
Lean export. It does not restrict the full audit at the end. -/

#print axioms Landau.Paper.solution_iff
#print axioms Landau.Paper.fisher_eq
#print axioms Landau.Paper.energy_split
#print axioms Landau.Paper.no_wait
#print axioms Landau.Paper.comparison
#print axioms Landau.Paper.positive_time
#print axioms Landau.Paper.strict
#print axioms Landau.Paper.equality
#print axioms Landau.Paper.optimal_factor
#print axioms Landau.Paper.well_posed
#print axioms Landau.Paper.entropy_law
#print axioms Landau.Paper.EntropyLaw.absolute
#print axioms Landau.Paper.EntropyLaw.derivative
#print axioms Landau.Paper.infinite_start
#print axioms Landau.Paper.Clocked.exponential
#print axioms Landau.Paper.Clocked.optimal
#print axioms Landau.Paper.unscaled_kernel
#print axioms Landau.Paper.unscaled_bound
#print axioms Landau.Velocity.JQHL.InitialValue.landau_maxwell
#print axioms Landau.Velocity.JQHL.sharp_exponent
#print axioms Landau.Velocity.JQHL.Slice.solve
#print axioms Landau.Velocity.JQHL.Solution.sharp
#print axioms Landau.Velocity.Density.collision_eq
#print axioms Landau.Velocity.Density.classical_collision_eq
#print axioms Landau.Velocity.planar_spectral_estimate
#print axioms Landau.Velocity.StaticHypotheses.estimate
#print axioms Landau.Plane.Moments.exact_identity
#print axioms Landau.Plane.appendix_table
#print axioms Landau.Plane.exact_table_identity
#print axioms Landau.Velocity.Weak.measure_estimates
#print axioms Landau.Velocity.Normalized.solve
#print axioms Landau.Velocity.Atom.Cloud.short_time
#print axioms Landau.Velocity.supremum_bounds
#print axioms Landau.Velocity.Walk.universal_realization
#print axioms Landau.Velocity.Walk.StandardDrivers.isometry
#print axioms Landau.Velocity.Walk.Motion.pathwise_unique
#print axioms Landau.Velocity.Atom.Cloud.in_principal_axes
#print axioms Landau.Velocity.Atom.Cloud.stochastic_limits

/-! Audit the complete imported project, including private helpers and generated
declarations. This file is a reporting tool and is not imported by the proof. -/

open Lean in
set_option maxHeartbeats 130000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  let mut loaded : NameSet := {}
  let mut unique : NameMap ConstantInfo := {}
  let mut repeated : Nat := 0
  let mut mods : Nat := 0
  let mut checked : Nat := 0
  let mut thms : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`Landau).isPrefixOf mod then continue
    loaded := loaded.insert mod
    mods := mods + 1
    unless data.constNames.size == data.constants.size do
      throwError "Module {mod} has inconsistent declaration metadata"
    for name in data.constNames, info in data.constants do
      unless name == info.name do throwError "Name mismatch at {name} in {mod}"
      if info.isUnsafe || info.isPartial then
        throwError "Project declaration {name} in {mod} is unsafe or partial"
      -- The same equational theorem may be generated in several modules.
      -- Merge it only after comparing its full record and its proof term.
      if let some prev := unique.find? name then
        unless info.isTheorem && prev == info && prev.type == info.type &&
            prev.value? true == info.value? true do
          throwError "Conflicting declarations for {name} in {mod}"
        repeated := repeated + 1
        continue
      unique := unique.insert name info
      checked := checked + 1
      if let .thmInfo _ := info then thms := thms + 1
      if let .axiomInfo _ := info then throwError "Unexpected axiom declaration {name} in {mod}"
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "Forbidden axiom {dep} used in {mod}, declaration {name}"
        seen := seen.insert dep
  let mut sources := 1
  for path in ← System.FilePath.walkDir "Landau" do
    if path.extension != some "lean" then continue
    let mod := (path.withExtension "").components.foldl Name.str .anonymous
    unless loaded.contains mod do throwError "Local proof module {mod} was not imported"
    sources := sources + 1
  unless loaded.contains `Landau && sources == mods && thms > 0 do
    throwError "Project source/module counts disagree, or no theorem was checked"
  logInfo m!"Read {checked + repeated} module entries, including {repeated} identical repeated theorem entries."
  logInfo m!"Checked {mods} Landau modules, {checked} declarations, {thms} theorem declarations (including compiler-generated auxiliaries)."
  logInfo "No project axioms, unsafe declarations or partial declarations."
  logInfo m!"Transitive axiom set: {seen.toArray.qsort Name.lt}"
