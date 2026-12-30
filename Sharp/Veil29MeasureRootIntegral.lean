module
public import Sharp.Veil29MeasureRootBound
public import Sharp.Veil29MeasureEnvelopeProd
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- Integrating a pointwise root-score derivative envelope over observations
gives the `423/32` displacement cost for every fixed interpolation time. -/
theorem jointScale_root_derivative_integral_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ δ : Ω → ℝ) (q c : ℝ)
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hδm : Measurable δ) (hδ2 : Integrable (fun ω => δ ω ^ 2) μ)
    (g : Space 1 → ℝ) (hgm : Measurable g)
    (hpoint : ∀ x, g x ^ 2 ≤ ∫ ω,
      jointScaleComponent σ τ q x ω *
        (δ ω ^ 2 / c ^ 2 *
          ((x 0 / jointScalePath σ τ q ω)^2 *
            envelope ((x 0 / jointScalePath σ τ q ω)^2))) ∂μ) :
    ∫ x : Space 1, g x ^ 2 ∂volume ≤
      ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ := by
  let E : Space 1 × Ω → ℝ := fun p =>
    jointScaleComponent σ τ q p.1 p.2 *
      (δ p.2 ^ 2 / c ^ 2 *
        ((p.1 0 / jointScalePath σ τ q p.2)^2 *
          envelope ((p.1 0 / jointScalePath σ τ q p.2)^2)))
  have hEm : Measurable E := by
    unfold E jointScaleComponent jointScalePath Landau.Velocity.gauss envelope
    have hx : Measurable (fun p : Space 1 × Ω => r2 p.1) :=
      Landau.Velocity.smooth_r2.continuous.measurable.comp measurable_fst
    fun_prop (disch := first | exact hx | assumption)
  have hE0 : ∀ p, 0 ≤ E p := by
    intro p
    unfold E jointScaleComponent jointScalePath envelope Landau.Velocity.gauss
    positivity
  have hprod : Integrable E (volume.prod μ) := by
    apply (integrable_prod_iff' hEm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [] with ω
      have hw : 0 < jointScalePath σ τ q ω :=
        lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
          (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))
      have hbase := scale_gauss_envelope_integrable
        (jointScalePath σ τ q ω) hw
      have heq : (fun x : Space 1 => E (x,ω)) = fun x =>
          (δ ω ^ 2 / c ^ 2) * (gauss (d := 1)
            (jointScalePath σ τ q ω ^ 2) x *
            ((x 0 / jointScalePath σ τ q ω)^2 *
              envelope ((x 0 / jointScalePath σ τ q ω)^2))) := by
        funext x
        unfold E jointScaleComponent
        ring
      rw [heq]
      exact hbase.const_mul _
    · have houter : Integrable (fun ω => δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ)) μ := by
        have hb := hδ2.const_mul (c⁻¹ ^ 2 * (423 / 32 : ℝ))
        apply hb.congr
        filter_upwards [] with ω
        field_simp [hc.ne']
      have hnormMeas : AEStronglyMeasurable
          (fun ω => ∫ x : Space 1, ‖E (x,ω)‖ ∂volume) μ :=
        hEm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      apply houter.mono' hnormMeas
      filter_upwards [] with ω
      have hw : 0 < jointScalePath σ τ q ω :=
        lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
          (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))
      have hval := scale_gauss_envelope_integral (jointScalePath σ τ q ω) hw
      have heq : (fun x : Space 1 => ‖E (x,ω)‖) = fun x =>
          (δ ω ^ 2 / c ^ 2) * (gauss (d := 1)
            (jointScalePath σ τ q ω ^ 2) x *
            ((x 0 / jointScalePath σ τ q ω)^2 *
              envelope ((x 0 / jointScalePath σ τ q ω)^2))) := by
        funext x
        rw [Real.norm_eq_abs, abs_of_nonneg (hE0 (x,ω))]
        unfold E jointScaleComponent
        ring
      rw [heq, integral_const_mul, hval]
      have hnon : 0 ≤ δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnon]
  have hmajor : Integrable (fun x : Space 1 => ∫ ω, E (x,ω) ∂μ) volume :=
    hprod.integral_prod_left
  have hgm2 : Measurable (fun x : Space 1 => g x ^ 2) := by fun_prop
  have hg2 : Integrable (fun x : Space 1 => g x ^ 2) volume := by
    apply hmajor.mono'
    · exact hgm2.aestronglyMeasurable
    · filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g x))]
      simpa [E, jointScaleComponent] using hpoint x
  calc
    _ ≤ ∫ x : Space 1, ∫ ω, E (x,ω) ∂μ ∂volume :=
      integral_mono_ae hg2 hmajor (ae_of_all _ fun x => by
        simpa [E, jointScaleComponent] using hpoint x)
    _ = ∫ p : Space 1 × Ω, E p ∂(volume.prod μ) := by
      rw [integral_prod E hprod]
    _ = ∫ ω, ∫ x : Space 1, E (x,ω) ∂volume ∂μ :=
      integral_prod_symm E hprod
    _ = ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      have hw : 0 < jointScalePath σ τ q ω :=
        lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
          (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))
      have hval := scale_gauss_envelope_integral (jointScalePath σ τ q ω) hw
      have heq : (fun x : Space 1 => E (x,ω)) = fun x =>
          (δ ω ^ 2 / c ^ 2) * (gauss (d := 1)
            (jointScalePath σ τ q ω ^ 2) x *
            ((x 0 / jointScalePath σ τ q ω)^2 *
              envelope ((x 0 / jointScalePath σ τ q ω)^2))) := by
        funext x
        unfold E jointScaleComponent
        ring
      rw [heq, integral_const_mul, hval]

end Veil29
end
end Landau.Sharp
