module
public import Sharp.Veil29MeasureRootIntegral
public import Sharp.Veil29MeasureEnvelopeProd
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- A jointly measurable family of root-score derivatives, dominated pointwise
by the posterior envelope, has the integrated `423/32` cost. -/
theorem jointScale_root_derivative_integral_bound_time
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (σ τ δ : Ω → ℝ) (c : ℝ)
    (hc : 0 < c) (hσ : ∀ ω, Real.sqrt c ≤ σ ω)
    (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hδm : Measurable δ) (hδ2 : Integrable (fun ω => δ ω ^ 2) μ)
    (g : Space 1 × ℝ → ℝ) (hgm : Measurable g)
    (hpoint : ∀ x q, q ∈ Ioo (0:ℝ) 1 → g (x,q)^2 ≤
      ∫ ω, jointScaleComponent σ τ q x ω *
        (δ ω ^ 2 / c ^ 2 *
          ((x 0 / jointScalePath σ τ q ω)^2 *
            envelope ((x 0 / jointScalePath σ τ q ω)^2))) ∂μ) :
    ∫ p : Space 1 × ℝ, g p ^ 2
        ∂(volume.prod (volume.restrict (Icc (0:ℝ) 1))) ≤
      ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
  let E : (Space 1 × ℝ) × Ω → ℝ := fun p =>
    jointScalePathEnvelope σ τ δ c (p.1.1,(p.1.2,p.2))
  have hE0 := jointScale_path_envelope_integrable_prod
    σ τ δ c hc hσ hτ hσm hτm hδm hδ2
  have hE : Integrable E ((volume.prod ν).prod μ) := by
    have hmap : Measure.map
        (MeasurableEquiv.prodAssoc : ((Space 1 × ℝ) × Ω) ≃ᵐ Space 1 × (ℝ × Ω))
        ((volume.prod ν).prod μ) = volume.prod (ν.prod μ) := by
      simpa [ν] using
        (Measure.prodAssoc_prod (μ := volume) (ν := ν) (τ := μ))
    rw [← hmap] at hE0
    exact hE0.comp_measurable
      (MeasurableEquiv.prodAssoc.measurable : Measurable
        (MeasurableEquiv.prodAssoc : ((Space 1 × ℝ) × Ω) → Space 1 × (ℝ × Ω)))
  have hmajor : Integrable (fun p : Space 1 × ℝ =>
      ∫ ω, E (p,ω) ∂μ) (volume.prod ν) := by
    exact hE.integral_prod_left
  have hgm2 : Measurable (fun p : Space 1 × ℝ => g p ^ 2) := by fun_prop
  have hqmem : ∀ᵐ q ∂ν, q ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ν.ae_ne (0:ℝ),
      ν.ae_ne (1:ℝ)] with q hq h0 h1
    exact ⟨lt_of_le_of_ne hq.1 (Ne.symm h0), lt_of_le_of_ne hq.2 h1⟩
  have hprodmem : ∀ᵐ p ∂(volume.prod ν),
      p ∈ (Set.univ : Set (Space 1)) ×ˢ Ioo (0:ℝ) 1 := by
    have hset : MeasurableSet ((Set.univ : Set (Space 1)) ×ˢ Ioo (0:ℝ) 1) :=
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Space 1))).prod measurableSet_Ioo
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (μ := volume) (ν := ν) hset).mpr
    filter_upwards [ae_of_all volume (fun x : Space 1 => Set.mem_univ x)] with x hx
    filter_upwards [hqmem] with q hq
    exact ⟨hx, hq⟩
  have hg2 : Integrable (fun p : Space 1 × ℝ => g p ^ 2) (volume.prod ν) := by
    apply hmajor.mono'
    · exact hgm2.aestronglyMeasurable
    · filter_upwards [hprodmem] with p hp
      rcases p with ⟨x,q⟩
      have h := hpoint x q hp.2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g (x,q)))]
      simpa [E, jointScalePathEnvelope, jointScaleComponent] using h
  have hcalc : ∫ p : Space 1 × ℝ, g p ^ 2 ∂(volume.prod ν) ≤
      ∫ _q in (0:ℝ)..1, ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ := by
    calc
      _ ≤ ∫ p : Space 1 × ℝ, ∫ ω, E (p,ω) ∂μ
            ∂(volume.prod ν) :=
        integral_mono_ae hg2 hmajor (by
          filter_upwards [hprodmem] with p hp
          rcases p with ⟨x,q⟩
          exact hpoint x q hp.2)
      _ = ∫ z : (Space 1 × ℝ) × Ω, E z ∂((volume.prod ν).prod μ) :=
        (integral_prod E hE).symm
      _ = ∫ _q in (0:ℝ)..1, ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ := by
        have hmap : Measure.map
            (MeasurableEquiv.prodAssoc : ((Space 1 × ℝ) × Ω) ≃ᵐ Space 1 × (ℝ × Ω))
            ((volume.prod ν).prod μ) = volume.prod (ν.prod μ) := by
          simpa [ν] using
            (Measure.prodAssoc_prod (μ := volume) (ν := ν) (τ := μ))
        have hEMap : AEStronglyMeasurable
            (jointScalePathEnvelope σ τ δ c)
            (Measure.map
              (MeasurableEquiv.prodAssoc : ((Space 1 × ℝ) × Ω) ≃ᵐ Space 1 × (ℝ × Ω))
              ((volume.prod ν).prod μ)) := by
          rw [hmap]
          exact hE0.aestronglyMeasurable
        calc
          _ = ∫ z : Space 1 × (ℝ × Ω),
              jointScalePathEnvelope σ τ δ c z ∂(volume.prod (ν.prod μ)) := by
            rw [← hmap]
            exact (integral_map
              (MeasurableEquiv.prodAssoc.measurable :
                Measurable (MeasurableEquiv.prodAssoc : ((Space 1 × ℝ) × Ω) → Space 1 × (ℝ × Ω))).aemeasurable
              hEMap).symm
          _ = _ := jointScale_path_envelope_integral_prod
            σ τ δ c hc hσ hτ hσm hτm hδm hδ2
  calc
    _ ≤ ∫ _q in (0:ℝ)..1,
        ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ := by
      simpa only [ν] using hcalc
    _ = ∫ ω, δ ω ^ 2 / c ^ 2 * (423 / 32 : ℝ) ∂μ := by
      rw [intervalIntegral.integral_const]
      norm_num

end Veil29
end
end Landau.Sharp
