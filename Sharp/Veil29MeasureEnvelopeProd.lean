module
public import Sharp.Veil29MeasurePosteriorEnvelope
public import Sharp.Veil29MixtureEnvelopeProd
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

def jointScalePathEnvelope {Ω : Type*} [MeasurableSpace Ω]
    (σ τ δ : Ω → ℝ) (c : ℝ)
    (p : Space 1 × (ℝ × Ω)) : ℝ :=
  gauss (d := 1) (jointScalePath σ τ p.2.1 p.2.2 ^ 2) p.1 *
    (δ p.2.2 ^ 2 / c ^ 2 *
      ((p.1 0 / jointScalePath σ τ p.2.1 p.2.2)^2 *
        envelope ((p.1 0 / jointScalePath σ τ p.2.1 p.2.2)^2)))

/-- The complete Gaussian envelope is integrable jointly in observation,
interpolation time, and an arbitrary probability label law. -/
theorem jointScale_path_envelope_integrable_prod
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ δ : Ω → ℝ) (c : ℝ)
    (hc : 0 < c) (hσ : ∀ ω, Real.sqrt c ≤ σ ω)
    (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hδm : Measurable δ) (hδ2 : Integrable (fun ω => δ ω ^ 2) μ) :
    Integrable (jointScalePathEnvelope σ τ δ c)
      (volume.prod ((volume.restrict (Icc (0:ℝ) 1)).prod μ)) := by
  let ν : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
  let H : ℝ → Ω → ℝ := fun q ω => jointScalePath σ τ q ω
  let F : Space 1 × (ℝ × Ω) → ℝ := jointScalePathEnvelope σ τ δ c
  have hmeas : Measurable F := by
    unfold F jointScalePathEnvelope jointScalePath Landau.Velocity.gauss envelope
    have hx : Measurable (fun z : Space 1 × (ℝ × Ω) => r2 z.1) :=
      Landau.Velocity.smooth_r2.continuous.measurable.comp measurable_fst
    fun_prop (disch := first | exact hx | assumption)
  have hnon : ∀ z, 0 ≤ F z := by
    intro z
    unfold F jointScalePathEnvelope
    unfold Landau.Velocity.gauss envelope
    positivity
  have hsupp : ∀ᵐ y ∂(ν.prod μ), y.1 ∈ Icc (0:ℝ) 1 := by
    have hprodmem : ∀ᵐ y ∂(ν.prod μ),
        y ∈ (Icc (0:ℝ) 1) ×ˢ Set.univ := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem
        (measurableSet_Icc.prod MeasurableSet.univ)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      filter_upwards [ae_of_all μ (fun ω => Set.mem_univ ω)] with ω hω
      exact ⟨hq, hω⟩
    filter_upwards [hprodmem] with y hy
    exact hy.1
  have hprod : Integrable F (volume.prod (ν.prod μ)) := by
    apply (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hsupp] with y hy
      rcases y with ⟨q, ω⟩
      have hq0 : 0 ≤ q := hy.1
      have hq1 : q ≤ 1 := hy.2
      have hw : 0 < jointScalePath σ τ q ω :=
        lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
          (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))
      have hbase := scale_gauss_envelope_integrable (jointScalePath σ τ q ω) hw
      have heq : (fun x : Space 1 => F (x, (q,ω))) =
          fun x => (δ ω ^ 2 / c ^ 2) *
            (gauss (d := 1) (jointScalePath σ τ q ω ^ 2) x *
              ((x 0 / jointScalePath σ τ q ω)^2 *
                envelope ((x 0 / jointScalePath σ τ q ω)^2))) := by
        funext x
        unfold F jointScalePathEnvelope
        ring
      rw [heq]
      exact hbase.const_mul _
    · have houterMeas : Measurable (fun y : ℝ × Ω => δ y.2 ^ 2 / c ^ 2 * (423 / 32 : ℝ)) := by
        fun_prop
      have houter : Integrable (fun y : ℝ × Ω => δ y.2 ^ 2 / c ^ 2 * (423 / 32 : ℝ))
          (ν.prod μ) := by
        have hω : Integrable (fun ω => δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ)) μ := by
          have hb := hδ2.const_mul ((c⁻¹)^2 * (423 / 32 : ℝ))
          apply hb.congr
          filter_upwards [] with ω
          field_simp [hc.ne']
        have hval : ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ =
            ((c⁻¹)^2 * (423 / 32 : ℝ)) * ∫ ω, δ ω ^ 2 ∂μ := by
          calc
            _ = ∫ ω, ((c⁻¹)^2 * (423 / 32 : ℝ)) * δ ω ^ 2 ∂μ := by
              apply integral_congr_ae
              filter_upwards [] with ω
              field_simp [hc.ne']
            _ = _ := integral_const_mul _ _
        apply (integrable_prod_iff houterMeas.aestronglyMeasurable).mpr
        refine ⟨ae_of_all _ (fun _ => hω), ?_⟩
        have hconst : Integrable (fun _ : ℝ =>
            ((c⁻¹)^2 * (423 / 32 : ℝ)) * ∫ ω, δ ω ^ 2 ∂μ) ν := integrable_const _
        exact hconst.congr (ae_of_all _ fun q => by simp [hval])
      have hI : Integrable (fun y : ℝ × Ω => ∫ x : Space 1, ‖F (x,y)‖)
          (ν.prod μ) := by
        refine houter.congr ?_
        filter_upwards [hsupp] with y hy
        have hq0 : 0 ≤ y.1 := hy.1
        have hq1 : y.1 ≤ 1 := hy.2
        have hw : 0 < jointScalePath σ τ y.1 y.2 :=
          lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
            (jointScalePath_lower σ τ c y.1 y.2 hq0 hq1 (hσ y.2) (hτ y.2))
        have hval := scale_gauss_envelope_integral (jointScalePath σ τ y.1 y.2) hw
        have hfun : (fun x : Space 1 => ‖F (x,y)‖) =
            fun x => (δ y.2 ^ 2 / c ^ 2) *
              (gauss (d := 1) (jointScalePath σ τ y.1 y.2 ^ 2) x *
                ((x 0 / jointScalePath σ τ y.1 y.2)^2 *
                  envelope ((x 0 / jointScalePath σ τ y.1 y.2)^2))) := by
          funext x
          rw [Real.norm_eq_abs, abs_of_nonneg (hnon (x,y))]
          unfold F jointScalePathEnvelope
          ring
        rw [hfun, integral_const_mul, hval]
      exact hI
  simpa [F, ν] using hprod

theorem jointScale_path_envelope_integral_prod
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ δ : Ω → ℝ) (c : ℝ)
    (hc : 0 < c) (hσ : ∀ ω, Real.sqrt c ≤ σ ω)
    (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hδm : Measurable δ) (hδ2 : Integrable (fun ω => δ ω ^ 2) μ) :
    ∫ p : Space 1 × (ℝ × Ω), jointScalePathEnvelope σ τ δ c p
        ∂(volume.prod ((volume.restrict (Icc (0:ℝ) 1)).prod μ)) =
      ∫ _q in (0:ℝ)..1, ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
  let F : Space 1 × (ℝ × Ω) → ℝ := jointScalePathEnvelope σ τ δ c
  have hprod : Integrable F (volume.prod (ν.prod μ)) := by
    simpa [F, ν] using jointScale_path_envelope_integrable_prod
      σ τ δ c hc hσ hτ hσm hτm hδm hδ2
  have hsection : ∀ᵐ y ∂(ν.prod μ),
      ∫ x : Space 1, F (x,y) = δ y.2 ^ 2 / c ^ 2 * (423 / 32 : ℝ) := by
    have hsupp : ∀ᵐ y ∂(ν.prod μ), y.1 ∈ Icc (0:ℝ) 1 := by
      have hset : ∀ᵐ y ∂(ν.prod μ), y ∈ (Icc (0:ℝ) 1) ×ˢ Set.univ := by
        apply (Measure.ae_prod_mem_iff_ae_ae_mem
          (measurableSet_Icc.prod MeasurableSet.univ)).mpr
        filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
        filter_upwards [ae_of_all μ (fun ω => Set.mem_univ ω)] with ω hω
        exact ⟨hq, hω⟩
      filter_upwards [hset] with y hy
      exact hy.1
    filter_upwards [hsupp] with y hy
    have hw : 0 < jointScalePath σ τ y.1 y.2 :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
        (jointScalePath_lower σ τ c y.1 y.2 hy.1 hy.2 (hσ y.2) (hτ y.2))
    have hval := scale_gauss_envelope_integral (jointScalePath σ τ y.1 y.2) hw
    have hfun : (fun x : Space 1 => F (x,y)) =
        fun x => (δ y.2 ^ 2 / c ^ 2) *
          (gauss (d := 1) (jointScalePath σ τ y.1 y.2 ^ 2) x *
            ((x 0 / jointScalePath σ τ y.1 y.2)^2 *
              envelope ((x 0 / jointScalePath σ τ y.1 y.2)^2))) := by
      funext x
      unfold F jointScalePathEnvelope
      ring
    rw [hfun, integral_const_mul, hval]
  have hG : Integrable (fun y : ℝ × Ω => δ y.2 ^ 2 / c ^ 2 * (423 / 32 : ℝ))
      (ν.prod μ) := by
    have hω : Integrable (fun ω => δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ)) μ := by
      have hb := hδ2.const_mul ((c⁻¹)^2 * (423 / 32 : ℝ))
      apply hb.congr
      filter_upwards [] with ω
      field_simp [hc.ne']
    have hval : ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ =
        ((c⁻¹)^2 * (423 / 32 : ℝ)) * ∫ ω, δ ω ^ 2 ∂μ := by
      calc
        _ = ∫ ω, ((c⁻¹)^2 * (423 / 32 : ℝ)) * δ ω ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with ω
          field_simp [hc.ne']
        _ = _ := integral_const_mul _ _
    have hm : Measurable (fun y : ℝ × Ω => δ y.2 ^ 2 / c ^ 2 * (423 / 32 : ℝ)) := by
      fun_prop
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun _ => hω), ?_⟩
    have hconst : Integrable (fun _ : ℝ =>
        ((c⁻¹)^2 * (423 / 32 : ℝ)) * ∫ ω, δ ω ^ 2 ∂μ) ν := integrable_const _
    exact hconst.congr (ae_of_all _ fun q => by simp [hval])
  calc
    _ = ∫ y, ∫ x : Space 1, F (x,y) ∂volume ∂(ν.prod μ) :=
      integral_prod_symm _ hprod
    _ = ∫ y, δ y.2 ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂(ν.prod μ) := by
      apply integral_congr_ae
      exact hsection
    _ = ∫ q, ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ ∂ν :=
      integral_prod _ hG
    _ = ∫ _q in (0:ℝ)..1, ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ := by
      simp only [ν]
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

end Veil29
end
end Landau.Sharp
