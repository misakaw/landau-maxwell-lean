module
public import Sharp.Veil29MeasureRootIntegrated
public import Sharp.Veil29MeasureRootContinuity
public import Sharp.Veil29MeasureEndpointScoreMeasurable
public import Sharp.Veil29IntervalCauchy
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Topology Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

private theorem interval_unit_integral_sq_le_of_integrable (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 1)
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1) :
    (∫ t in (0:ℝ)..1, g t)^2 ≤ ∫ t in (0:ℝ)..1, g t ^ 2 := by
  let m : ℝ := ∫ t in (0:ℝ)..1, g t
  have hvar : 0 ≤ ∫ t in (0:ℝ)..1, (g t - m)^2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t ht => sq_nonneg _)
  have hvarEq : (∫ t in (0:ℝ)..1, (g t - m)^2) =
      (∫ t in (0:ℝ)..1, g t ^ 2) - m ^ 2 := by
    calc
      _ = ∫ t in (0:ℝ)..1, (g t ^ 2 - (2*m)*g t + m^2) := by
        apply intervalIntegral.integral_congr
        intro t ht
        ring
      _ = (∫ t in (0:ℝ)..1, g t ^ 2) -
          (∫ t in (0:ℝ)..1, (2*m)*g t) +
          ∫ t in (0:ℝ)..1, (fun _ : ℝ => m^2) t := by
        rw [intervalIntegral.integral_add
          (hg2.sub (hg.const_mul (2*m)))
          (intervalIntegrable_const (μ := volume) (a := (0:ℝ)) (b := 1))]
        rw [intervalIntegral.integral_sub hg2 (hg.const_mul (2*m))]
      _ = (∫ t in (0:ℝ)..1, g t ^ 2) - m ^ 2 := by
        simp [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, m]
        ring
  rw [hvarEq] at hvar
  dsimp [m] at hvar
  linarith

/-- The density-weighted endpoint score discrepancy has the `423/32` L²
bound for every probability law on labels. -/
theorem jointScale_root_score_endpoint_integral_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ]
    (σ τ : Ω → ℝ) (c : ℝ)
    (hc : 0 < c) (hσ : ∀ ω, Real.sqrt c ≤ σ ω)
    (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hδ2 : Integrable (fun ω => (τ ω - σ ω)^2) μ) :
    Integrable (fun x : Space 1 => jointScaleDensity μ σ τ 0 x *
        (jointScaleScore μ σ τ 0 x - jointScaleScore μ τ τ 0 x)^2) volume ∧
      ∫ x : Space 1,
        jointScaleDensity μ σ τ 0 x *
          (jointScaleScore μ σ τ 0 x - jointScaleScore μ τ τ 0 x)^2 ∂volume ≤
        ∫ ω, (τ ω - σ ω)^2 / c^2 * (423 / 32 : ℝ) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
  let f : Space 1 × ℝ → ℝ := fun p =>
    jointScaleRootScorePath μ σ τ p.1 (jointScaleScore μ τ τ 0 p.1) p.2
  let g : Space 1 × ℝ → ℝ := fun p =>
    if p.2 ∈ Ioo (0:ℝ) 1 then deriv (fun q => f (p.1,q)) p.2 else 0
  have hgm : Measurable g := by
    have hf := jointScaleRootScorePath_measurable_of_reference
      (μ := μ) σ τ (fun x => jointScaleScore μ τ τ 0 x) hσm hτm
      (jointScaleEndpointScore_measurable (μ := μ) τ hτm)
    have hquot (u : ℝ) : Measurable (fun p : Space 1 × ℝ =>
        if p.2 ∈ Ioo (0:ℝ) 1 then
          u⁻¹ * (f (p.1,p.2 + u) - f p) else 0) := by
      have hshift : Measurable (fun p : Space 1 × ℝ =>
          (p.1,p.2 + u)) := measurable_fst.prodMk
            (measurable_snd.add measurable_const)
      have hquot : Measurable (fun p : Space 1 × ℝ =>
          u⁻¹ * (f (p.1,p.2 + u) - f p)) := by
        exact measurable_const.mul ((hf.comp hshift).sub hf)
      exact Measurable.ite (measurableSet_preimage measurable_snd measurableSet_Ioo)
        hquot measurable_const
    apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ)) hquot
    rw [tendsto_pi_nhds]
    intro p
    by_cases hp : p.2 ∈ Ioo (0:ℝ) 1
    · have hder := jointScaleRootScorePath_deriv_eq_posterior
        (μ := μ) σ τ p.1 p.2 (min (p.2/2) ((1-p.2)/2)) c hc hp.1 hp.2
        (by have h0 : 0 < p.2 := hp.1; have h1 : p.2 < 1 := hp.2; positivity)
        (min_le_left _ _) (min_le_right _ _)
        hσ hτ hσm hτm hδ2
      have hderiv' : HasDerivAt (fun z => f (p.1,z))
          (deriv (fun z => f (p.1,z)) p.2) p.2 := by
        rw [show deriv (fun z => f (p.1,z)) p.2 =
          deriv (fun z => jointScaleRootScorePath μ σ τ p.1
            (jointScaleScore μ τ τ 0 p.1) z) p.2 by rfl]
        rw [hder.deriv]
        exact hder
      have ht := hderiv'.tendsto_slope_zero
      have hp' : 0 < p.2 ∧ p.2 < 1 := by simpa [Set.mem_Ioo] using hp
      simpa [g, hp', slope_def_field] using ht
    · have hz : Tendsto (fun u : ℝ => (0:ℝ)) (𝓝[≠] (0:ℝ)) (nhds 0) := tendsto_const_nhds
      have hnot : ¬ (0 < p.2 ∧ p.2 < 1) := by simpa [Set.mem_Ioo] using hp
      simp [g, Set.mem_Ioo, hnot]
  have hpoint : ∀ x q, q ∈ Ioo (0:ℝ) 1 → g (x,q)^2 ≤
      ∫ ω, jointScaleComponent σ τ q x ω *
        ((τ ω - σ ω)^2 / c^2 *
          ((x 0 / jointScalePath σ τ q ω)^2 *
            envelope ((x 0 / jointScalePath σ τ q ω)^2))) ∂μ := by
    intro x q hq
    let ε := min (q/2) ((1-q)/2)
    have hε : 0 < ε := by
      dsimp [ε]
      apply lt_min <;> linarith [hq.1, hq.2]
    have hroot := jointScaleRootScorePath_deriv_sq_le
      (μ := μ) σ τ x q ε c hc hq.1 hq.2 hε
      (min_le_left _ _) (min_le_right _ _) hσ hτ hσm hτm hδ2
    have heq : g (x,q) = deriv (fun z => f (x,z)) q := by
      change (if q ∈ Ioo (0:ℝ) 1 then deriv (fun z => f (x,z)) q else 0) = _
      simp [hq]
    calc
      g (x,q)^2 = deriv (fun z => f (x,z)) q ^ 2 := by rw [heq]
      _ ≤ jointScaleDensity μ σ τ q x *
          ∫ ω, jointScalePosteriorDensity μ σ τ q x ω *
            ((τ ω - σ ω)^2 / c^2 *
              ((x 0 / jointScalePath σ τ q ω)^2 *
                envelope ((x 0 / jointScalePath σ τ q ω)^2))) ∂μ := by
        simpa [f] using hroot
      _ = ∫ ω, jointScaleComponent σ τ q x ω *
            ((τ ω - σ ω)^2 / c^2 *
              ((x 0 / jointScalePath σ τ q ω)^2 *
                envelope ((x 0 / jointScalePath σ τ q ω)^2))) ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with ω
        simp [jointScalePosteriorDensity, jointScaleComponent]
        have hd := jointScaleDensity_pos (μ := μ) σ τ q x c hc
          (le_of_lt hq.1) (le_of_lt hq.2) hσ hτ hσm hτm
        field_simp
  have hE0 := jointScale_path_envelope_integrable_prod
    σ τ (fun ω => τ ω - σ ω) c hc hσ hτ hσm hτm
    (hτm.sub hσm) (by simpa using hδ2)
  have hE : Integrable
      (fun z : (Space 1 × ℝ) × Ω =>
        jointScalePathEnvelope σ τ (fun ω => τ ω - σ ω) c
          (z.1.1,(z.1.2,z.2))) ((volume.prod ν).prod μ) := by
    have hmap : Measure.map
        (MeasurableEquiv.prodAssoc : ((Space 1 × ℝ) × Ω) ≃ᵐ Space 1 × (ℝ × Ω))
        ((volume.prod ν).prod μ) = volume.prod (ν.prod μ) := by
      simpa [ν] using (Measure.prodAssoc_prod (μ := volume) (ν := ν) (τ := μ))
    rw [← hmap] at hE0
    exact hE0.comp_measurable
      (MeasurableEquiv.prodAssoc.measurable : Measurable
        (MeasurableEquiv.prodAssoc : ((Space 1 × ℝ) × Ω) → Space 1 × (ℝ × Ω)))
  have hmajor : Integrable (fun p : Space 1 × ℝ =>
      ∫ ω, jointScalePathEnvelope σ τ (fun ω => τ ω - σ ω) c
        (p.1,(p.2,ω)) ∂μ) (volume.prod ν) := hE.integral_prod_left
  have hprod : Integrable (fun p : Space 1 × ℝ => g p ^ 2) (volume.prod ν) := by
    have hgm2 : Measurable (fun p : Space 1 × ℝ => g p ^ 2) := by fun_prop
    apply hmajor.mono' hgm2.aestronglyMeasurable
    have hqmem : ∀ᵐ q ∂ν, q ∈ Ioo (0:ℝ) 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ν.ae_ne (0:ℝ), ν.ae_ne (1:ℝ)]
        with q hq h0 h1
      exact ⟨lt_of_le_of_ne hq.1 (Ne.symm h0), lt_of_le_of_ne hq.2 h1⟩
    have hprodmem : ∀ᵐ p ∂(volume.prod ν),
        p ∈ (Set.univ : Set (Space 1)) ×ˢ Ioo (0:ℝ) 1 := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem
        (μ := volume) (ν := ν)
        ((MeasurableSet.univ : MeasurableSet (Set.univ : Set (Space 1))).prod
          measurableSet_Ioo)).mpr
      filter_upwards [ae_of_all volume (fun x : Space 1 => Set.mem_univ x)] with x hx
      filter_upwards [hqmem] with q hq
      exact ⟨hx,hq⟩
    filter_upwards [hprodmem] with p hp
    rcases hp with ⟨_,hp⟩
    rcases p with ⟨x,q⟩
    have h := hpoint x q hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g (x,q)))]
    simpa [g, jointScalePathEnvelope, jointScaleComponent] using h
  have hsection : ∀ᵐ x ∂volume, Integrable (fun q => g (x,q)^2) ν :=
    hprod.prod_right_ae
  have hendpoint : ∀ᵐ x ∂volume,
      f (x,0)^2 ≤ ∫ q, g (x,q)^2 ∂ν := by
    filter_upwards [hsection] with x hx
    have hgmeas : Measurable (fun q => g (x,q)) :=
      hgm.comp (measurable_const.prodMk measurable_id)
    have hmajor1 : Integrable (fun q : ℝ => 1 + g (x,q)^2) ν :=
      (integrable_const 1).add hx
    have hgint : Integrable (fun q => g (x,q)) ν := by
      apply hmajor1.mono' hgmeas.aestronglyMeasurable
      filter_upwards [] with q
      rw [Real.norm_eq_abs]
      have hs : |g (x,q)| ^ 2 = g (x,q)^2 := sq_abs _
      nlinarith [sq_nonneg (|g (x,q)| - 1/2), hs]
    have hpathcont := jointScaleRootScorePath_continuousOn (μ := μ)
      σ τ x (jointScaleScore μ τ τ 0 x) c hc hσ hτ hσm hτm
    have hderiv : ∀ q ∈ Ioo (0:ℝ) 1,
        HasDerivAt (fun z => f (x,z)) (g (x,q)) q := by
      intro q hq
      let ε := min (q/2) ((1-q)/2)
      have hε : 0 < ε := by
        dsimp [ε]
        apply lt_min <;> linarith [hq.1, hq.2]
      have hh := jointScaleRootScorePath_deriv_eq_posterior
        (μ := μ) σ τ x q ε c hc hq.1 hq.2 hε
        (min_le_left _ _) (min_le_right _ _) hσ hτ hσm hτm hδ2
      change HasDerivAt (fun z => f (x,z))
        (if 0 < q ∧ q < 1 then deriv (fun z => f (x,z)) q else 0) q
      simp only [hq.1, hq.2]
      rw [hh.deriv]
      exact hh
    have hInt : IntervalIntegrable (fun q => g (x,q)) volume 0 1 := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le
        (by norm_num : (0:ℝ) ≤ 1)).2
      simpa [ν, IntegrableOn] using hgint
    have hInt2 : IntervalIntegrable (fun q => g (x,q)^2) volume 0 1 := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le
        (by norm_num : (0:ℝ) ≤ 1)).2
      simpa [ν, IntegrableOn] using hx
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0:ℝ) ≤ 1) hpathcont hderiv hInt
    have hzero : f (x,1) = 0 := by
      simp [f, jointScaleRootScorePath, jointScaleScore,
        jointScaleScoreNumerator, jointScaleDensity, jointScaleComponent, jointScalePath]
    have hpathzero : jointScaleRootScorePath μ σ τ x
        (jointScaleScore μ τ τ 0 x) 1 = 0 := by
      simpa [f] using hzero
    have hC := interval_unit_integral_sq_le_of_integrable
      (fun q => g (x,q)) hInt hInt2
    rw [hFTC, hpathzero] at hC
    have hinterval : (∫ q in (0:ℝ)..1, g (x,q)^2) =
        ∫ q, g (x,q)^2 ∂ν := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      rw [← integral_Icc_eq_integral_Ioc]
    change f (x,0)^2 ≤ ∫ q, g (x,q)^2 ∂ν
    rw [← hinterval]
    simpa [f] using hC
  have hleftf : Integrable (fun x : Space 1 => f (x,0)^2) volume := by
    have hmaj := hprod.integral_prod_left
    have href0 := jointScaleEndpointScore_measurable (μ := μ) τ hτm
    have hfmeas := jointScaleRootScorePath_measurable_of_reference
      (μ := μ) σ τ (fun x => jointScaleScore μ τ τ 0 x) hσm hτm href0
    have hfm : Measurable (fun x : Space 1 => f (x,0)^2) :=
      (hfmeas.comp (measurable_id.prodMk measurable_const)).pow_const 2
    apply hmaj.mono' hfm.aestronglyMeasurable
    filter_upwards [hendpoint] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f (x,0)))]
    simpa [ν] using hx
  have hscaleEq : ∀ x : Space 1,
      jointScaleDensity μ σ τ 0 x *
        (jointScaleScore μ σ τ 0 x - jointScaleScore μ τ τ 0 x)^2 = f (x,0)^2 := by
    intro x
    have hp := jointScaleDensity_pos (μ := μ) σ τ 0 x c hc (by norm_num) (by norm_num)
      hσ hτ hσm hτm
    change jointScaleDensity μ σ τ 0 x *
        (jointScaleScore μ σ τ 0 x - jointScaleScore μ τ τ 0 x)^2 =
      (Real.sqrt (jointScaleDensity μ σ τ 0 x) *
        (jointScaleScore μ σ τ 0 x - jointScaleScore μ τ τ 0 x))^2
    rw [mul_pow, Real.sq_sqrt (le_of_lt hp)]
  have hleft : Integrable (fun x : Space 1 =>
      jointScaleDensity μ σ τ 0 x *
        (jointScaleScore μ σ τ 0 x - jointScaleScore μ τ τ 0 x)^2) volume := by
    apply hleftf.congr
    filter_upwards [] with x
    exact (hscaleEq x).symm
  have hendpointWeighted : ∀ᵐ x ∂volume,
      jointScaleDensity μ σ τ 0 x *
        (jointScaleScore μ σ τ 0 x - jointScaleScore μ τ τ 0 x)^2 ≤
          ∫ q, g (x,q)^2 ∂ν := by
    filter_upwards [hendpoint] with x hx
    rw [hscaleEq x]
    exact hx
  have henergy := jointScale_root_derivative_integral_bound_time
    σ τ (fun ω => τ ω - σ ω) c hc hσ hτ hσm hτm
    (hτm.sub hσm) (by simpa using hδ2) g hgm hpoint
  refine ⟨hleft, ?_⟩
  calc
    _ ≤ ∫ x : Space 1, ∫ q, g (x,q)^2 ∂ν ∂volume :=
      integral_mono_ae hleft hprod.integral_prod_left hendpointWeighted
    _ = ∫ p : Space 1 × ℝ, g p ^ 2 ∂(volume.prod ν) :=
      (integral_prod _ hprod).symm
    _ ≤ ∫ ω, (τ ω - σ ω)^2 / c^2 * (423 / 32 : ℝ) ∂μ := henergy

end Veil29
end
end Landau.Sharp
