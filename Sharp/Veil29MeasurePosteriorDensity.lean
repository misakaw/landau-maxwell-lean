module
public import Sharp.Veil29MeasureScore
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

def jointScalePosteriorDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (σ τ : Ω → ℝ) (q : ℝ) (x : Space 1) (ω : Ω) : ℝ :=
  jointScaleComponent σ τ q x ω / jointScaleDensity μ σ τ q x

theorem jointScalePosteriorDensity_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ : Ω → ℝ) (q : ℝ) (x : Space 1) (c : ℝ)
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ) :
    Integrable (jointScalePosteriorDensity μ σ τ q x) μ := by
  have hcomp := jointScaleComponent_integrable (μ := μ) σ τ q x c hc hq0 hq1
    hσ hτ hσm hτm
  have hD : 0 < jointScaleDensity μ σ τ q x :=
    jointScaleDensity_pos σ τ q x c hc hq0 hq1 hσ hτ hσm hτm
  have hEq : (fun ω => jointScaleComponent σ τ q x ω /
      jointScaleDensity μ σ τ q x) = fun ω =>
        jointScaleComponent σ τ q x ω * (jointScaleDensity μ σ τ q x)⁻¹ := by
    funext ω
    ring
  change Integrable (fun ω => jointScaleComponent σ τ q x ω /
    jointScaleDensity μ σ τ q x) μ
  rw [hEq]
  exact hcomp.mul_const _

theorem jointScalePosteriorDensity_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ : Ω → ℝ) (q : ℝ) (x : Space 1) (c : ℝ)
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ) :
    0 ≤ᵐ[μ] jointScalePosteriorDensity μ σ τ q x := by
  have hD : 0 < jointScaleDensity μ σ τ q x :=
    jointScaleDensity_pos σ τ q x c hc hq0 hq1 hσ hτ hσm hτm
  filter_upwards [] with ω
  unfold jointScalePosteriorDensity
  have hpath : 0 < jointScalePath σ τ q ω :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
      (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))
  exact div_nonneg (gauss_pos x (sq_pos_of_pos hpath)).le hD.le

theorem jointScalePosteriorDensity_mass
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ : Ω → ℝ) (q : ℝ) (x : Space 1) (c : ℝ)
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ) :
    ∫ ω, jointScalePosteriorDensity μ σ τ q x ω ∂μ = 1 := by
  have hI := jointScaleComponent_integrable (μ := μ) σ τ q x c hc hq0 hq1
    hσ hτ hσm hτm
  have hD : 0 < jointScaleDensity μ σ τ q x :=
    jointScaleDensity_pos σ τ q x c hc hq0 hq1 hσ hτ hσm hτm
  have hEq : (fun ω => jointScalePosteriorDensity μ σ τ q x ω) =
      fun ω => jointScaleComponent σ τ q x ω *
        (jointScaleDensity μ σ τ q x)⁻¹ := by
    funext ω
    simp [jointScalePosteriorDensity, div_eq_mul_inv]
  rw [hEq, integral_mul_const]
  change jointScaleDensity μ σ τ q x *
    (jointScaleDensity μ σ τ q x)⁻¹ = 1
  field_simp [hD.ne']

theorem jointScalePosteriorDensity_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ : Ω → ℝ) (q : ℝ) (x : Space 1) (c : ℝ)
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ) :
    ∀ ω, jointScalePosteriorDensity μ σ τ q x ω ≤
      (Real.sqrt (Real.pi * (2*c)))⁻¹ / jointScaleDensity μ σ τ q x := by
  have hD : 0 < jointScaleDensity μ σ τ q x :=
    jointScaleDensity_pos σ τ q x c hc hq0 hq1 hσ hτ hσm hτm
  intro ω
  have hscale := jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω)
  have hpos : 0 < jointScalePath σ τ q ω :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc) hscale
  have hvar : c ≤ jointScalePath σ τ q ω ^ 2 := by
    have hroot0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    have hscale0 : 0 ≤ jointScalePath σ τ q ω := le_trans hroot0 hscale
    have hh := (sq_le_sq₀ hroot0 hscale0).2 hscale
    rw [Real.sq_sqrt hc.le] at hh
    exact hh
  have hden : Real.sqrt (Real.pi * (2*c)) ≤
      Real.sqrt (Real.pi * (2*jointScalePath σ τ q ω ^ 2)) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ 2*Real.pi)]
  have hbound : jointScaleComponent σ τ q x ω ≤ (Real.sqrt
      (Real.pi * (2*c)))⁻¹ := by
    unfold jointScaleComponent
    have hgauss := gauss_bound (d := 1) x (sq_pos_of_pos hpos)
    have hden0 : 0 < Real.sqrt (Real.pi * (2*c)) := by positivity
    have hden1 : 0 < Real.sqrt
        (Real.pi * (2*jointScalePath σ τ q ω ^ 2)) := by positivity
    have hinv : (Real.sqrt (Real.pi *
          (2*jointScalePath σ τ q ω ^ 2)))⁻¹ ≤
        (Real.sqrt (Real.pi * (2*c)))⁻¹ :=
      (inv_le_inv₀ hden1 hden0).2 hden
    have hgauss0 : gauss (d := 1) (jointScalePath σ τ q ω ^ 2) x ≤
        (Real.sqrt (Real.pi *
          (2*jointScalePath σ τ q ω ^ 2)))⁻¹ := by simpa using hgauss
    exact hgauss0.trans hinv
  unfold jointScalePosteriorDensity
  exact (div_le_div_of_nonneg_right hbound hD.le)

end Veil29
end
end Landau.Sharp
