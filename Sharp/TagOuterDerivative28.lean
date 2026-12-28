module
public import Sharp.TagOuterBound28
public import Sharp.TagHeatAverage
public import Sharp.TagHeatFubini
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option linter.style.haveILetI false

variable {d : ℕ} {φ : Space d → ℝ}

private theorem tag_outer_test_aesm (ρ : Measure (Space d)) [IsProbabilityMeasure ρ]
    (b : ℝ) (hφ : Continuous φ) :
    AEStronglyMeasurable
      (fun z : Space d => gauss 1 z * pairing ρ (fun y => φ (y+Real.sqrt b • z))) volume := by
  let f : Space d × Space d → ℝ := fun p => gauss 1 p.1 * φ (p.2+Real.sqrt b • p.1)
  have hf : Continuous f := by fun_prop
  have hm := hf.aestronglyMeasurable.integral_prod_right'
    (μ := volume) (ν := ρ)
  convert hm using 1
  ext z
  simp [f, pairing, integral_const_mul]

private theorem tag_outer_field_aesm (ρ : Measure (Space d)) [IsProbabilityMeasure ρ]
    (M : Space d) (r a : ℝ) (hφ : ContDiff ℝ ∞ φ) (hd : 2 ≤ d) :
    AEStronglyMeasurable
      (fun z : Space d => gauss 1 z *
        pairing ρ (fun y => tag_heat_field M r a φ y z)) volume := by
  let f : Space d × Space d → ℝ := fun p =>
    gauss 1 p.1 * tag_heat_field M r a φ p.2 p.1
  have hf : Continuous f := by
    exact ((smooth_gauss 1).continuous.comp continuous_fst).mul
      ((tag_field_cont hd hφ M r a).comp continuous_swap)
  have hm := hf.aestronglyMeasurable.integral_prod_right'
    (μ := volume) (ν := ρ)
  convert hm using 1
  ext z
  simp [f, pairing, integral_const_mul]

theorem tag_heat_outer_deriv28 [NeZero d] (μ : Measure (Space d)) (δ : ℝ)
    (hμ : Standard μ) (hd : 2 ≤ d) (hδ : MinDiffusion μ δ) (z₀ : Space d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s => ∫ z : Space d, gauss 1 z *
        pairing (tagResidualCurve μ δ z₀ s)
          (fun x => φ (x+Real.sqrt (bandClock d δ s) • z)))
      (∫ z : Space d, gauss 1 z *
        pairing (tagResidualCurve μ δ z₀ t)
          (fun y => tag_heat_field (tagResidual μ δ t) (Real.sqrt (bandClock d δ t))
            (tag_heat_speed d δ t) φ y z)) t := by
  let H := tagResidualSystem_linear_solution hμ hd hδ.1 hδ.2.2 z₀
  obtain ⟨A,hA,hAevent⟩ := tag_speed_loc_bounded hd hδ.1 hδ.2.1 ht
  obtain ⟨C,hC,hbound⟩ := tag_heat_field_bound hd hφ hc hA
  let J : Set ℝ := {s | 0 < s ∧ |tag_heat_speed d δ s| ≤ A}
  have hJ : J ∈ 𝓝 t := by
    filter_upwards [lt_mem_nhds ht,hAevent] with s hs₁ hs₂
    exact ⟨hs₁,hs₂.2⟩
  let F : ℝ → Space d → ℝ := fun s z => gauss 1 z *
    pairing (tagResidualCurve μ δ z₀ s)
      (fun x => φ (x+Real.sqrt (bandClock d δ s) • z))
  let F' : ℝ → Space d → ℝ := fun s z => gauss 1 z *
    pairing (tagResidualCurve μ δ z₀ s)
      (fun y => tag_heat_field (tagResidual μ δ s) (Real.sqrt (bandClock d δ s))
        (tag_heat_speed d δ s) φ y z)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [lt_mem_nhds ht] with s hs
    letI : IsProbabilityMeasure (tagResidualCurve μ δ z₀ s) := H.prob s hs.le
    exact tag_outer_test_aesm _ (bandClock d δ s) hφ.continuous
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hK0 : 0 ≤ K := by
    have := hK (0 : Space d)
    exact (norm_nonneg _).trans this
  have hFint : Integrable (F t) volume := by
    letI : IsProbabilityMeasure (tagResidualCurve μ δ z₀ t) := H.prob t ht.le
    have hp (z : Space d) :
        ‖pairing (tagResidualCurve μ δ z₀ t)
          (fun x => φ (x+Real.sqrt (bandClock d δ t) • z))‖ ≤ K := by
      unfold pairing
      calc
        ‖∫ x, φ (x+Real.sqrt (bandClock d δ t) • z) ∂tagResidualCurve μ δ z₀ t‖ ≤
            ∫ _x : Space d, K ∂tagResidualCurve μ δ z₀ t :=
          norm_integral_le_of_norm_le (integrable_const K)
            (ae_of_all _ fun x => hK _)
        _ = K := by simp
    have hbase : Integrable (fun z : Space d => gauss 1 z * K) volume :=
      (mean_gauss d zero_lt_one).integrable.mul_const K
    refine hbase.mono' (tag_outer_test_aesm _ (bandClock d δ t) hφ.continuous) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos _ zero_lt_one)]
    exact mul_le_mul_of_nonneg_left (hp z) (gauss_pos _ zero_lt_one).le
  let Mₜ := tagResidual μ δ t
  let rₜ := Real.sqrt (bandClock d δ t)
  let aₜ := tag_heat_speed d δ t
  have hF'meas : AEStronglyMeasurable (F' t) volume := by
    letI : IsProbabilityMeasure (tagResidualCurve μ δ z₀ t) := H.prob t ht.le
    simpa [F', Mₜ, rₜ, aₜ] using
      tag_outer_field_aesm (tagResidualCurve μ δ z₀ t) Mₜ rₜ aₜ hφ hd
  have hbound_int : Integrable (fun z : Space d => gauss 1 z * (C*(1+r2 z))) volume :=
    tag_gaussian_bound_int d C
  have hbound : ∀ᵐ z ∂volume, ∀ s ∈ J, ‖F' s z‖ ≤ gauss 1 z * (C*(1+r2 z)) := by
    filter_upwards with z
    intro s hs
    letI : IsProbabilityMeasure (tagResidualCurve μ δ z₀ s) := H.prob s hs.1.le
    have hM : ∀ i, |tagResidual μ δ s i| ≤ 2 := by
      intro i
      exact tag_residual_bound hd hμ hδ hs.1.le i
    have hr := tag_width_bound hd hδ.2.1 hs.1
    have ha : |tag_heat_speed d δ s| ≤ A := hs.2
    have hφs (y : Space d) :
        |tag_heat_field (tagResidual μ δ s) (Real.sqrt (bandClock d δ s))
          (tag_heat_speed d δ s) φ y z| ≤ C*(1+r2 z) :=
      hbound (tagResidual μ δ s) hM _ _ hr ha y z
    have hp :
        ‖pairing (tagResidualCurve μ δ z₀ s)
          (fun y => tag_heat_field (tagResidual μ δ s) (Real.sqrt (bandClock d δ s))
            (tag_heat_speed d δ s) φ y z)‖ ≤ C*(1+r2 z) := by
      unfold pairing
      calc
        ‖∫ y, tag_heat_field (tagResidual μ δ s) (Real.sqrt (bandClock d δ s))
            (tag_heat_speed d δ s) φ y z ∂tagResidualCurve μ δ z₀ s‖ ≤
          ∫ _y : Space d, C*(1+r2 z) ∂tagResidualCurve μ δ z₀ s :=
          norm_integral_le_of_norm_le (integrable_const _)
            (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hφs y)
        _ = C*(1+r2 z) := by simp
    simp only [F', Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos _ zero_lt_one)]
    exact mul_le_mul_of_nonneg_left hp (gauss_pos _ zero_lt_one).le
  have hdiff : ∀ᵐ z ∂volume, ∀ s ∈ J, HasDerivAt (F · z) (F' s z) s := by
    filter_upwards with z
    intro s hs
    have hsample := tag_heat_sample_general μ δ hμ hd hδ.1 hδ.2.1 hδ.2.2 z₀ z hφ hc hs.1
    have hmul := hsample.const_mul (gauss 1 z)
    simpa [F,F',pairing,tag_heat_field,tag_heat_speed,integral_const_mul] using hmul
  have hIntDeriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (x₀ := t) (s := J) (bound := fun z => gauss 1 z * (C*(1+r2 z)))
    hJ hF_meas hFint hF'meas hbound hbound_int hdiff
  simpa [F,F'] using hIntDeriv.2

#print axioms tag_heat_outer_deriv28

end
end Landau.Sharp
