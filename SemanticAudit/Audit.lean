import SemanticAudit.Verified

/-! Read-only reporting. This module is not imported by any proof. -/

#print Article.OriginalStatement
#print Article.InputBound
#print Article.PairBound
#print Article.RegularPath
#print Article.SmoothQuestion
#print Article.SmoothPDEQuestion
#print Landau.Paper.V
#print Landau.Paper.radiusSq
#print Landau.Paper.A
#print Landau.Paper.partialD
#print Landau.Paper.collision
#print Landau.Paper.inTime
#print Landau.Paper.Admissible
#print Landau.Paper.Solution
#print Landau.Paper.RootGradient
#print Landau.Paper.form
#print Landau.Paper.fisher
#print Landau.Paper.production
#print Article.Benchmark
#print Article.Correspondence
#print Article.DirectPDEQuestion
#print Article.SameSolutions
#print Article.TabaryCauchy
#print Article.currentTerm
#print Article.current
#print Article.landauOp
#print Article.CauchyPDE
#print Article.adiff
#print Article.adrift
#print Article.flux
#print Article.strongOp
#print Article.a
#print Article.K
#print Article.derivAt
#print Article.mass
#print Article.energy
#print Article.Admissible
#print Article.B
#print Article.pairing
#print Article.TimeTest
#print Article.timeIntegrand
#print Article.OpenTimeTest
#print Article.qform
#print Article.rep
#print Article.Represents
#print Article.AllClassicalValues
#print Article.WellPosed
#print Article.Question
#print Article.TabaryD
#print Article.pairGradient
#print Article.TabaryQuestion
#print Article.TabaryMixed
#print Article.ClassicalQuestion
#print Article.MixedQuestion
#print Article.EarlierTheorem
#print Article.AllMasses
#print Article.PositiveValues
#print Article.ClassicalScore
#print Article.Weak
#print Article.Integrated
#print Article.Dcl
#print Article.F
#print Article.Gradient
#print Article.cost
#print Article.classicalD
#print Article.Normalized

#check Article.exact_equivalence
#check Article.question_iff_original
#check Article.original_term
#check Article.from_original
#check Article.question_iff_all_masses
#check Article.profile_iff
#check Article.Weak.restart
#check Article.Weak.normalized_path
#check Article.inputBound_iff
#check Article.original_optimal_factor
#check Article.mass_counterexample
#check Article.values_singleton
#check Article.same_values
#check Article.any_relation_iff
#check Article.Weak.approximate
#check Article.smooth_of_tabary
#check Article.question_of_smooth
#check Article.classical_iff_tabary
#check Article.question_iff_tabary
#check Article.question_iff_classical
#check Article.question_iff_smooth
#check Article.smooth_iff_smooth_pde
#check Article.question_iff_smooth_pde
#check Article.well_posed_from_flow
#check Article.Weak.finite_by_smoothing
#check Landau.Velocity.ArticleFlow.density_from_flow
#check Landau.Velocity.ArticleFlow.positive_from_flow
#check Landau.Velocity.ArticleFlow.mix_score
#check Landau.Velocity.ArticleFlow.finite_mix_of_scores
#check Landau.Velocity.ArticleFlow.finite_mix_path
#check Landau.Velocity.ArticleFlow.finite_flow
#check Article.bump_input
#check Article.rescale_input
#check Article.finite_nonclassical
#check Landau.Paper.optimal_factor
#check Landau.Paper.positive_time
#check Landau.Velocity.JQHL.InitialValue.landau_maxwell
#check Article.verified
#check Article.no_wait_explicit
#check Article.answer
#check Article.mixed_answer
#check Article.classical_answer
#check Article.all_masses
#check Article.original_all_masses
#check Article.earlier_theorem
#check Article.positive_values
#check Article.all_classical_values
#check Article.well_posed
#check Article.Weak.initial_trace
#check Article.Weak.right_continuity
#check Article.Weak.classical_trace
#check Article.Weak.smooth_slice
#check Article.Weak.real_rate
#check Article.Weak.classical_two_times
#check Article.Weak.unit_rate
#check Article.Weak.vacuum
#check Article.Weak.from_input
#check Article.Weak.finite_positive
#check Article.Weak.initial_value
#check Article.Weak.mass_at
#check Article.all_rates_iff_endpoint
#check Article.normalized_iff
#check Article.normalized_positive_directions
#check Article.admissible_iff
#check Article.weak_iff
#check Article.open_equation_iff
#check Article.zeroExtend_timeTest_iff
#check Article.gradient_iff
#check Article.F_eq
#check Article.Dcl_eq
#check Article.no_truncation
#check Article.cost_measures
#check Article.no_gradient
#check Article.Dcl_congr
#check Article.ClassicalScore.equality
#check Article.ClassicalScore.differential_control
#check Article.derivative_ae
#check Article.classicalD_eq
#check Article.collisionD_eq
#check Article.counterexample
#check Article.classical_counterexample
#check Article.sharp_normalized_example
#check Article.infinite_example
#check Article.same_time_equation
#check Article.Integrated.decay
#check Article.Weak.integrated
#check Article.Weak.B_continuous
#check Article.B_absolute
#check Article.law_pairing_cont
#check Article.clock_coefficient
#check Article.of_process
#check Article.normalized_infinite_example
#check Article.ClassicalScore.pair_eq
#check Article.ClassicalScore.tabary
#check Article.Represents.tabary_value
#check Article.tabary_answer
#check Article.tabary_mixed
#check Article.length_sq_euclidean
#check Article.volume_euclidean
#check Article.integral_euclidean
#check Article.admissible_euclidean
#check Article.tests_euclidean
#check Article.derivative_euclidean
#check Article.hessian_euclidean
#check Article.kernel_euclidean
#check Article.Admissible.moments
#check Article.score_iff
#check Article.tabary_direct
#check Article.tabary_direct_decay
#check Article.primitive_tests
#check Article.complete
#check Article.correspondence
#check Article.pde_answer
#check Article.same_solutions
#check Article.question_iff_pde
#check Article.question_iff_tabary_mixed
#check Article.question_iff_mixed
#check Article.Weak.same_class
#check Article.Weak.change_version
#check Article.Weak.at_zero
#check Article.Weak.positive_version
#check Article.Weak.tabary_version
#check Article.Weak.direct_value
#check Article.Weak.pair_deriv
#check Article.TabaryCauchy.weak
#check Article.TabaryCauchy.pointwise
#check Article.TabaryCauchy.no_wait
#check Article.TabaryCauchy.classical_no_wait
#check Article.TabaryCauchy.pairwise
#check Article.TabaryCauchy.trace_dissipation
#check Article.CauchyPDE.weak
#check Article.PositiveVersion.rate_pointwise
#check Article.PositiveVersion.tabary
#check Article.pde_counterexample
#check Article.pde_infinite_example
#check Article.current_integrable
#check Article.landauOp_eq
#check Article.adiff_div
#check Article.classical_pairing
#check Article.coefficients
#check Article.FluxCheck.current_limit
#check Article.FluxCheck.div_kernel
#check Article.FluxCheck.raw_eq_average
#check Article.Spatial.strong_pairing
#check Article.pair_time
#check Article.qform_nonneg
#check Article.Gradient.integrals
#check Article.Admissible.pairing_integrable
#check Article.gradientCost_integrand_nonneg
#check Article.classicalD_integrand_nonneg
#check Article.TabaryD_integrand_nonneg
#check Article.gradientCost_integrand_aemeasurable
#check Article.classicalD_integrand_aemeasurable
#check Article.TabaryD_integrand_aemeasurable
#check Landau.Velocity.ArticleFlow.moves_original
#check Landau.Velocity.ArticleFlow.normalized_path
#check Landau.Velocity.ArticleFlow.variable_joint_pos
#check Landau.Velocity.ArticleFlow.variance_deriv
#check Article.raw_zero_of_flat
#check Article.cube_mismatch
#check Article.naive_estimate_false
#check Landau.Paper.solution_iff
#check Landau.Paper.no_wait
#check Article.ClassicalScore.finite_closed

#print axioms Article.exact_equivalence
#print axioms Article.question_iff_original
#print axioms Article.original_term
#print axioms Article.from_original
#print axioms Article.question_iff_all_masses
#print axioms Article.profile_iff
#print axioms Article.Weak.restart
#print axioms Article.Weak.normalized_path
#print axioms Article.inputBound_iff
#print axioms Article.original_optimal_factor
#print axioms Article.mass_counterexample
#print axioms Article.values_singleton
#print axioms Article.same_values
#print axioms Article.any_relation_iff
#print axioms Article.Weak.approximate
#print axioms Article.smooth_of_tabary
#print axioms Article.question_of_smooth
#print axioms Article.classical_iff_tabary
#print axioms Article.question_iff_tabary
#print axioms Article.question_iff_classical
#print axioms Article.question_iff_smooth
#print axioms Article.smooth_iff_smooth_pde
#print axioms Article.question_iff_smooth_pde
#print axioms Article.well_posed_from_flow
#print axioms Article.Weak.finite_by_smoothing
#print axioms Landau.Velocity.ArticleFlow.density_from_flow
#print axioms Landau.Velocity.ArticleFlow.positive_from_flow
#print axioms Landau.Velocity.ArticleFlow.mix_score
#print axioms Landau.Velocity.ArticleFlow.finite_mix_of_scores
#print axioms Landau.Velocity.ArticleFlow.finite_mix_path
#print axioms Landau.Velocity.ArticleFlow.finite_flow
#print axioms Article.bump_input
#print axioms Article.rescale_input
#print axioms Article.finite_nonclassical
#print axioms Landau.Paper.optimal_factor
#print axioms Landau.Paper.positive_time
#print axioms Landau.Velocity.JQHL.InitialValue.landau_maxwell
#print axioms Article.verified
#print axioms Article.no_wait_explicit
#print axioms Article.answer
#print axioms Article.mixed_answer
#print axioms Article.classical_answer
#print axioms Article.all_masses
#print axioms Article.original_all_masses
#print axioms Article.earlier_theorem
#print axioms Article.positive_values
#print axioms Article.all_classical_values
#print axioms Article.well_posed
#print axioms Article.Weak.initial_trace
#print axioms Article.Weak.right_continuity
#print axioms Article.Weak.classical_trace
#print axioms Article.Weak.smooth_slice
#print axioms Article.Weak.real_rate
#print axioms Article.Weak.classical_two_times
#print axioms Article.Weak.unit_rate
#print axioms Article.Weak.vacuum
#print axioms Article.Weak.from_input
#print axioms Article.Weak.finite_positive
#print axioms Article.Weak.initial_value
#print axioms Article.Weak.mass_at
#print axioms Article.all_rates_iff_endpoint
#print axioms Article.normalized_iff
#print axioms Article.normalized_positive_directions
#print axioms Article.admissible_iff
#print axioms Article.weak_iff
#print axioms Article.open_equation_iff
#print axioms Article.zeroExtend_timeTest_iff
#print axioms Article.gradient_iff
#print axioms Article.F_eq
#print axioms Article.Dcl_eq
#print axioms Article.no_truncation
#print axioms Article.cost_measures
#print axioms Article.no_gradient
#print axioms Article.Dcl_congr
#print axioms Article.ClassicalScore.equality
#print axioms Article.ClassicalScore.differential_control
#print axioms Article.derivative_ae
#print axioms Article.classicalD_eq
#print axioms Article.collisionD_eq
#print axioms Article.counterexample
#print axioms Article.classical_counterexample
#print axioms Article.sharp_normalized_example
#print axioms Article.infinite_example
#print axioms Article.same_time_equation
#print axioms Article.Integrated.decay
#print axioms Article.Weak.integrated
#print axioms Article.Weak.B_continuous
#print axioms Article.B_absolute
#print axioms Article.law_pairing_cont
#print axioms Article.clock_coefficient
#print axioms Article.of_process
#print axioms Article.normalized_infinite_example
#print axioms Article.ClassicalScore.pair_eq
#print axioms Article.ClassicalScore.tabary
#print axioms Article.Represents.tabary_value
#print axioms Article.tabary_answer
#print axioms Article.tabary_mixed
#print axioms Article.length_sq_euclidean
#print axioms Article.volume_euclidean
#print axioms Article.integral_euclidean
#print axioms Article.admissible_euclidean
#print axioms Article.tests_euclidean
#print axioms Article.derivative_euclidean
#print axioms Article.hessian_euclidean
#print axioms Article.kernel_euclidean
#print axioms Article.Admissible.moments
#print axioms Article.score_iff
#print axioms Article.tabary_direct
#print axioms Article.tabary_direct_decay
#print axioms Article.primitive_tests
#print axioms Article.complete
#print axioms Article.correspondence
#print axioms Article.pde_answer
#print axioms Article.same_solutions
#print axioms Article.question_iff_pde
#print axioms Article.question_iff_tabary_mixed
#print axioms Article.question_iff_mixed
#print axioms Article.Weak.same_class
#print axioms Article.Weak.change_version
#print axioms Article.Weak.at_zero
#print axioms Article.Weak.positive_version
#print axioms Article.Weak.tabary_version
#print axioms Article.Weak.direct_value
#print axioms Article.Weak.pair_deriv
#print axioms Article.TabaryCauchy.weak
#print axioms Article.TabaryCauchy.pointwise
#print axioms Article.TabaryCauchy.no_wait
#print axioms Article.TabaryCauchy.classical_no_wait
#print axioms Article.TabaryCauchy.pairwise
#print axioms Article.TabaryCauchy.trace_dissipation
#print axioms Article.CauchyPDE.weak
#print axioms Article.PositiveVersion.rate_pointwise
#print axioms Article.PositiveVersion.tabary
#print axioms Article.pde_counterexample
#print axioms Article.pde_infinite_example
#print axioms Article.current_integrable
#print axioms Article.landauOp_eq
#print axioms Article.adiff_div
#print axioms Article.classical_pairing
#print axioms Article.coefficients
#print axioms Article.FluxCheck.current_limit
#print axioms Article.FluxCheck.div_kernel
#print axioms Article.FluxCheck.raw_eq_average
#print axioms Article.Spatial.strong_pairing
#print axioms Article.pair_time
#print axioms Article.qform_nonneg
#print axioms Article.Gradient.integrals
#print axioms Article.Admissible.pairing_integrable
#print axioms Article.gradientCost_integrand_nonneg
#print axioms Article.classicalD_integrand_nonneg
#print axioms Article.TabaryD_integrand_nonneg
#print axioms Article.gradientCost_integrand_aemeasurable
#print axioms Article.classicalD_integrand_aemeasurable
#print axioms Article.TabaryD_integrand_aemeasurable
#print axioms Landau.Velocity.ArticleFlow.moves_original
#print axioms Landau.Velocity.ArticleFlow.normalized_path
#print axioms Landau.Velocity.ArticleFlow.variable_joint_pos
#print axioms Landau.Velocity.ArticleFlow.variance_deriv
#print axioms Article.raw_zero_of_flat
#print axioms Article.cube_mismatch
#print axioms Article.naive_estimate_false
#print axioms Landau.Paper.solution_iff
#print axioms Landau.Paper.no_wait
#print axioms Article.ClassicalScore.finite_closed

/-! Audit all declarations, including those that do not lie on the path to the main theorem.
Adapted from the verification loop in Lean/Audit.lean. -/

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
  let mut added : Nat := 0
  let mut declCount : Nat := 0
  let mut thmCount : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let isNew := (`SemanticAudit).isPrefixOf mod
    if !isNew && !(`Landau).isPrefixOf mod then continue
    if isNew then added := added + 1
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
      if isNew then declCount := declCount + 1
      if let .thmInfo _ := info then
        thms := thms + 1
        if isNew then thmCount := thmCount + 1
      if let .axiomInfo _ := info then throwError "Unexpected axiom declaration {name} in {mod}"
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "Forbidden axiom {dep} used in {mod}, declaration {name}"
        seen := seen.insert dep
  for path in ← System.FilePath.walkDir "Lean/Landau" do
    if path.extension != some "lean" then continue
    let mod := (path.withExtension "").components.drop 1 |>.foldl Name.str .anonymous
    unless loaded.contains mod do throwError "Original module {mod} was not imported"
  let mut sources := 0
  for path in ← System.FilePath.walkDir "SemanticAudit" do
    if path.extension != some "lean" then continue
    let mod := (path.withExtension "").components.foldl Name.str .anonymous
    if mod == `SemanticAudit.Audit || mod == `SemanticAudit.ExportAll then continue
    unless loaded.contains mod do throwError "Missing audit module {mod}"
    sources := sources + 1
  unless loaded.contains `Landau && loaded.contains `SemanticAudit.Verified &&
      mods - added == 336 && sources == added && thmCount > 0 do
    throwError "Module or source counts disagree"
  logInfo m!"Original modules: {mods - added}. New modules: {added}. All modules: {mods}."
  logInfo m!"All declarations: {checked}. Theorems: {thms}. Repeated identical records: {repeated}."
  logInfo m!"New unique declarations: {declCount}. New theorems including auxiliaries: {thmCount}."
  logInfo "No project axioms, unsafe declarations or partial declarations."
  logInfo m!"Transitive axiom set: {seen.toArray.qsort Name.lt}"

/-! Read-only check of project references after elaboration. Lean and Mathlib declarations cannot depend
on this project and are boundaries of the traversal. The seeds of a statement
check are constants in its type. For each visited project declaration, inspect
the type, the body (also opaque), constructors and recursor rules. -/

open Lean in
set_option maxHeartbeats 800000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let kernel := env.toKernelEnv
  let mut owner : NameMap Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Landau).isPrefixOf mod || (`SemanticAudit).isPrefixOf mod do continue
    for ci in data.constants do
      let n := ci.name
      let some checked := kernel.find? n | throwError "Missing project declaration {n}"
      unless ci == checked && ci.type == checked.type && ci.value? true == checked.value? true do
        throwError "Kernel and module records differ for {n}"
      if owner.contains n then
        unless ci.isTheorem do throwError "Non-theorem duplicate {n}"
        continue
      owner := owner.insert n mod
  let some oldBound := kernel.find? ``Landau.Paper.no_wait | throwError "Missing original theorem"
  let some spec := kernel.find? ``Article.OriginalStatement | throwError "Missing original type"
  let some statement := spec.value? true | throwError "No expression for OriginalStatement"
  -- Lean can extract the evidence that 2 is at least two into a named proof
  -- in a definition body. Expand only that generated theorem, if present.
  let helper := `Article.OriginalStatement._proof_1
  let expanded := statement.replace fun e => do
    guard (e.isConstOf helper)
    let ci ← kernel.find? helper
    guard ci.isTheorem
    ci.value? true
  unless oldBound.type == expanded do
    throwError "Expression mismatch between OriginalStatement and the type of Paper.no_wait"
  logInfo m!"OriginalStatement matches Paper.no_wait (alpha-equivalence). Expanded numeral helper: {statement != expanded}."
  -- The existential witness must have the prescribed mass, for every m.
  let some oldFactor := kernel.find? ``Landau.Paper.optimal_factor | throwError "Missing sharpness theorem"
  let some copyFactor := kernel.find? ``Article.original_optimal_factor | throwError "Missing sharpness check"
  unless oldFactor.type == copyFactor.type do
    throwError "Expression mismatch in the full optimal_factor statement"
  logInfo "Full optimal_factor types match, including the witness mass (alpha-equivalence)."
  let ext := #[`SemanticAudit.Source, `SemanticAudit.Score, `SemanticAudit.Tabary,
    `SemanticAudit.Benchmark, `SemanticAudit.PDE, `SemanticAudit.Literal, `SemanticAudit.Profile,
    `SemanticAudit.SmoothTarget]
  let targets := #[``Article.no_wait_explicit,
    ``Article.complete,
    ``Article.original_term,
    ``Article.from_original,
    ``Article.exact_equivalence,
    ``Article.profile_iff,
    ``Article.Weak.restart,
    ``Article.Weak.normalized_path,
    ``Article.question_iff_original,
    ``Article.question_iff_all_masses,
    ``Article.same_solutions,
    ``Article.values_singleton,
    ``Article.any_relation_iff,
    ``Article.question_iff_pde,
    ``Article.question_iff_tabary_mixed,
    ``Article.question_iff_mixed,
    ``Article.question_iff_tabary,
    ``Article.question_iff_classical,
    ``Article.question_iff_smooth,
    ``Article.question_iff_smooth_pde,
    ``Article.Weak.approximate,
    ``Article.well_posed_from_flow,
    ``Article.Weak.finite_by_smoothing,
    ``Article.ClassicalScore.equality,
    ``Article.pde_answer,
    ``Article.naive_estimate_false,
    ``Article.pde_counterexample,
    ``Article.finite_nonclassical,
    ``Article.Weak.initial_trace]
  let predicates := #[``Article.Admissible, ``Article.Normalized, ``Article.Weak,
    ``Article.Gradient, ``Article.Dcl, ``Article.TabaryD, ``Article.TabaryCauchy,
    ``Landau.Paper.Solution, ``Landau.Paper.production, ``Article.OriginalStatement]
  let mut localDeps : NameMap (Array Name) := {}
  for root in targets ++ predicates do
    let some originInfo := kernel.find? root | throwError "No kernel record for {root}"
    for stmt in #[true, false] do
      if stmt && predicates.contains root then continue
      let mut todo := if stmt then originInfo.type.getUsedConstants else #[root]
      let mut visited : NameSet := {}
      let mut modules : NameSet := {}
      while !todo.isEmpty do
        let n := todo.back!
        todo := todo.pop
        if visited.contains n then continue
        let some m := owner.find? n | continue
        visited := visited.insert n
        modules := modules.insert m
        let some ci := kernel.find? n | throwError "No kernel constant for {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial constant {n}"
        if let .axiomInfo _ := ci then throwError "Project axiom {n}"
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
        localDeps := localDeps.insert n deps
        todo := todo ++ deps
      unless !visited.isEmpty do throwError "No project roots for {root}"
      if stmt || predicates.contains root then
        for m in modules.toArray do
          let former := #[``Article.question_iff_original, ``Article.original_term,
            ``Article.exact_equivalence, ``Article.OriginalStatement,
            ``Landau.Paper.Solution, ``Landau.Paper.production].contains root
          unless ext.contains m || (former && (m == `SemanticAudit.Original ||
            m == `Landau.PaperStatement)) do throwError "Unexpected module {m} in statement/definition {root}"
        if predicates.contains root then
          logInfo m!"definition {root} -> {visited.toArray.qsort Name.lt}"
        else
          logInfo m!"statement {root} -> {modules.toArray.qsort Name.lt}"
      else
        if visited.contains ``Article.of_process then throwError "Uses of_process at {root}"
        if root == ``Article.no_wait_explicit && !(visited.contains ``Landau.Paper.no_wait) then
          throwError "No reference to original bound"
        let old := visited.contains ``Landau.Paper.no_wait
        let ans := visited.contains ``Article.answer
        let stochastic := modules.contains `SemanticAudit.Process
        if stochastic then throwError "Unwanted dependency on Process in {root}"
        let package := visited.contains ``Landau.Velocity.JQHL.InitialValue.landau_maxwell
        let fin := visited.contains ``Landau.Paper.positive_time
        let independent := #[``Article.exact_equivalence,
          ``Article.profile_iff,
          ``Article.Weak.restart,
          ``Article.Weak.normalized_path,
          ``Article.question_iff_original,
          ``Article.question_iff_all_masses,
          ``Article.same_solutions,
          ``Article.values_singleton,
          ``Article.any_relation_iff,
          ``Article.question_iff_pde,
          ``Article.question_iff_tabary_mixed,
          ``Article.question_iff_mixed,
          ``Article.question_iff_tabary,
          ``Article.question_iff_classical,
          ``Article.question_iff_smooth,
          ``Article.question_iff_smooth_pde,
          ``Article.Weak.approximate,
          ``Article.well_posed_from_flow,
          ``Article.Weak.finite_by_smoothing,
          ``Article.ClassicalScore.equality]
        if independent.contains root then
          if old || ans || package || fin || visited.contains ``Article.all_masses ||
              visited.contains ``Landau.Velocity.static_estimate ||
              visited.contains ``Landau.Velocity.planar_spectral_estimate ||
              visited.contains ``Landau.Paper.well_posed || visited.contains ``Article.Weak.initial_trace then
            throwError "The transfer uses a known estimate at {root}"
        logInfo m!"proof {root} -> {visited.toArray.size} local declarations, {modules.toArray.size} modules. Paper.no_wait={old}, Article.answer={ans}, Paper.positive_time={fin}, landau_maxwell={package}, Process={stochastic}"
      if root == ``Article.Weak || root == ``Article.TabaryCauchy ||
          root == ``Landau.Paper.Solution then
        for n in #[``Landau.Paper.production, ``Landau.Paper.fisher, ``Article.Dcl, ``Article.TabaryD, ``Article.Question, ``Article.DirectPDEQuestion] do
          if visited.contains n then throwError "{root} refers to {n}"
        if root == ``Article.TabaryCauchy && visited.contains ``Article.Weak then
          throwError "The classical solution class assumes the weak equation"
  logInfo "Verified 20 designated transfers and auxiliary results without the decay package."
  logInfo "All statement, definition and proof reference checks passed."
