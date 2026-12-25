module

public import Landau.SupremumResult
public import Landau.PlaneOrder
public import Landau.FourierPlanarEstimate

@[expose] public section

/-!
# Sharp entropy production decay for the Landau–Maxwell equation

Main entry points are `JQHL.InitialValue.landau_maxwell` for the exponential
decay and the rational comparison,
`JQHL.sharp_exponent` for optimality at arbitrary mass, and
`JQHL.Slice.solve` for existence and uniqueness. These statements require
no additional spectral, regularization or entropy assumptions.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}


open Dynamics Atom

/-- The planar spectral estimate in either orientation of the axes. -/
theorem planar_spectral_estimate : PlanarSpectralEstimate :=
  both_axes FourierBridge.planar_bound_01

theorem static_estimate (hd : 2 ≤ d) : StaticEstimate d :=
  all_static hd (fun _ => planar_spectral_estimate)

/-- The static inequality, including both nonpositive remainder terms. -/
theorem StaticHypotheses.estimate {u : Space d → ℝ} (h : StaticHypotheses u) (hd : 2 ≤ d) :
    phi u (diffusion u) (order d) + 2 * (closedD (densityOf u)).toReal ≤
      -(closedD (densityOf u)).toReal ^ 2 / (64*d) - imbalance (diffusion u) ^ 2 / 128 :=
  h.inequality hd (fun _ => planar_spectral_estimate)

variable {f : ℝ → Space d → ℝ} {ρ : Space d → ℝ} {m s : ℝ}

theorem DensitySolution.sharp (h : DensitySolution f) : SharpDecay f :=
  h.sharp_of_static (static_estimate h.weakEq.dim)

theorem JQHL.Solution.sharp (h : JQHL.Solution f) (hm : 0 < ∫ v, f 0 v) : SharpDecay f :=
  h.sharp_of_static hm (static_estimate h.dim)

theorem JQHL.InitialValue.sharp (h : JQHL.InitialValue f ρ)
    (hm : 0 < ∫ v, ρ v) : SharpDecay f :=
  h.decay_of_static hm (static_estimate h.dim)

/-- Exponential decay, the rational comparison, the immediate finiteness and the equality case.
Here m is the mass of the initial datum. The dimension requirement is a
field of the weak solution. See `comparison` for the infinite branch. -/
theorem JQHL.InitialValue.landau_maxwell (h : JQHL.InitialValue f ρ)
    (hm : 0 < m) (hmass : (∫ v, ρ v) = m) :
    (∀ s t : ℝ, 0 ≤ s → s ≤ t →
      closedD (f t) ≤ ENNReal.ofReal (Real.exp (-2*m*(t-s))) * closedD (f s)) ∧
    (∀ s t : ℝ, 0 ≤ s → s < t →
      perMass m (f t) ≤ comparison d (m*(t-s)) (perMass m (f s)) ∧
      comparison d (m*(t-s)) (perMass m (f s)) ≤
        ENNReal.ofReal (128*d / (Real.exp (2*m*(t-s))-1))) ∧
    (∀ t : ℝ, 0 < t → closedD (f t) ≠ ⊤) ∧
    (∀ s t : ℝ, 0 ≤ s → s < t → 0 < closedD (f s) →
      closedD (f t) < ENNReal.ofReal (Real.exp (-2*m*(t-s))) * closedD (f s)) ∧
    (∀ s t : ℝ, 0 ≤ s → s < t →
      (closedD (f t) = ENNReal.ofReal (Real.exp (-2*m*(t-s))) * closedD (f s) ↔
        Maxwellian (f s))) :=
  (h.sharp (hmass.symm ▸ hm)).physical h.dim hm (h.initial_mass.trans hmass)

theorem JQHL.Slice.solve (h : JQHL.Slice ρ) (hd : 2 ≤ d) (hm : 0 < ∫ v, ρ v) :
    ∃ f, JQHL.InitialValue f ρ ∧ Measurable (Function.uncurry f) ∧ SharpDecay f ∧
      ∀ g, JQHL.InitialValue g ρ → ∀ t, 0 ≤ t → f t =ᵐ[volume] g t :=
  h.solution_of_static hd hm (static_estimate hd)

/-- Estimates for general normalized initial measures, without a choice
of principal axes in the hypotheses. -/
structure MeasureEstimates (ν : Curve d) : Prop where
  normalized : Normalized (ν 0)
  covariance : ∀ t, 0 ≤ t → ∀ i j, rawMoment (ν t) i j =
    (if i = j then 1-thermalFactor d t else 0) + thermalFactor d t * rawMoment (ν 0) i j
  elliptic : ∀ t, 0 ≤ t → ∀ z, (1-thermalFactor d t)*r2 z ≤ mediumForm (ν t) z
  density : ∀ t, 0 < t → Density (canonicalDensity (ν t)) ∧
    ν t = densityMeasure (canonicalDensity (ν t)) ∧
    closedD (canonicalDensity (ν t)) ≤ ENNReal.ofReal (128*d / (Real.exp (2*t)-1)) ∧
    closedD (canonicalDensity (ν t)) ≠ ⊤
  comparison : ∀ s t, 0 < s → s ≤ t →
    closedD (canonicalDensity (ν t)) ≤
      extendedDecayProfile (128*d) (t-s) (closedD (canonicalDensity (ν s))) ∧
    closedD (canonicalDensity (ν t)) ≤
      ENNReal.ofReal (Real.exp (-2*(t-s))) * closedD (canonicalDensity (ν s))
  entropy : ∀ t, 0 < t → Integrable (entropyIntegrand (canonicalDensity (ν t)))
  balance : IntegratedLoss (entropyAt ν) (dissipationAt ν)
  derivative : ∀ s t, 0 < s → s ≤ t → AbsolutelyContinuousOnInterval (entropyAt ν) s t ∧
    ∀ᵐ x ∂volume.restrict (Icc s t), HasDerivAt (entropyAt ν) (-dissipationAt ν x) x

theorem Weak.measure_estimates (h : Weak ν) (h₀ : Normalized (ν 0)) : MeasureEstimates ν := by
  have hS : StaticEstimate d := static_estimate h.dim
  exact ⟨h₀,fun _ => h.covariance_formula h₀,fun _ => h.ellipticity h₀,
    fun _ => h.regular_normalized hS h₀,fun _ _ => h.positive_decay hS h₀,
    fun _ => h.entropy_integrable hS h₀,h.entropy_balance hS h₀,
    fun _ _ => h.entropy_derivative hS h₀⟩

theorem Normalized.solve (h₀ : Normalized μ) (hd : 2 ≤ d) :
    ∃ ν : Curve d, Weak ν ∧ ν 0 = μ ∧ (∀ ξ, Weak ξ → ξ 0 = μ → EqOn ν ξ (Ici 0)) ∧
      MeasureEstimates ν := by
  obtain ⟨ν,h,he,hu⟩ := h₀.wellPosed hd
  exact ⟨ν,h,he,hu,h.measure_estimates (he.symm ▸ h₀)⟩

/-- Short-time limits for finitely many atoms, including the full constant term in entropy. -/
theorem Atom.Cloud.short_time {ι : Type*} [Fintype ι] {A : Cloud ι d}
    (hs : Normalized A.start) (hd : 2 ≤ d) :
    ∃ ν : Curve d, Weak ν ∧ ν 0 = A.start ∧
      (∀ ξ, Weak ξ → ξ 0 = A.start → EqOn ν ξ (Ici 0)) ∧
      Measurable (Function.uncurry (ballDensity ν)) ∧
      (∀ t, 0 < t → Density (ballDensity ν t) ∧ ν t = densityMeasure (ballDensity ν t)) ∧
      AtomicLimits ν A :=
  Atom.Cloud.solution hs hd (static_estimate hd)

/-- Both fixed-time bounds and the short-time lower limit from collinear data. -/
theorem supremum_bounds (hd : 2 ≤ d) : SupremumBounds d :=
  supremum_bounds_of_static hd (static_estimate hd)


end
end Landau.Velocity
