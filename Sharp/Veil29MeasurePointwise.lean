module
public import Sharp.Veil29MeasureComponentMeasurable
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

theorem jointScaleComponent_path_deriv
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (x : Space 1) (c q : ℝ) (hc : 0 < c)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω) :
    ∀ ω, HasDerivAt (fun z => jointScaleComponent σ τ z x ω)
      (deriv (fun z => jointScaleComponent σ τ z x ω) q) q := by
  intro ω
  apply jointScaleComponent_hasDerivAt
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
    (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))

theorem jointScaleScoreComponent_path_deriv
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (x : Space 1) (c q : ℝ) (hc : 0 < c)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω) :
    ∀ ω, HasDerivAt (fun z => jointScaleComponent σ τ z x ω *
      (-(x 0) / jointScalePath σ τ z ω ^ 2))
      (deriv (fun z => jointScaleComponent σ τ z x ω *
        (-(x 0) / jointScalePath σ τ z ω ^ 2)) q) q := by
  intro ω
  apply jointScaleScoreComponent_hasDerivAt
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
    (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))

end Veil29
end
end Landau.Sharp
