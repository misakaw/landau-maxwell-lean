module
public import Sharp.Veil29MixtureEnvelopeProd
public import Sharp.Flex29Posterior
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

theorem scaleMixture_score_energy_le_423
    {n : ℕ} (weight σ τ : Fin n → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hc : 0 < c) (hσ : ∀ i, Real.sqrt c ≤ σ i)
    (hτ : ∀ i, Real.sqrt c ≤ τ i) :
    ∫ x : Space 1, (scaleMixtureRootScorePath weight σ τ x 0)^2 ≤
      (423 / 32 : ℝ) * ∑ i, weight i * ((τ i - σ i)^2 / c^2) := by
  have hprod := scaleMixtureEnvelope_integrable_prod weight σ τ c hw hc hσ hτ
  have hR : Integrable (fun x : Space 1 =>
      ∫ q in (0:ℝ)..1, scaleMixtureEnvelope weight σ τ c (x,q)) volume := by
    have h := hprod.integral_prod_left
    have heq : (fun x : Space 1 =>
        ∫ q in (0:ℝ)..1, scaleMixtureEnvelope weight σ τ c (x,q)) =
        fun x => ∫ q, scaleMixtureEnvelope weight σ τ c (x,q)
          ∂(volume.restrict (Icc (0:ℝ) 1)) := by
      funext x
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc]
    rw [heq]
    exact h
  have hLcont : Continuous (fun x : Space 1 =>
      (scaleMixtureRootScorePath weight σ τ x 0)^2) := by
    have hR0 : ∀ i, Continuous (fun x : Space 1 =>
        gauss (d := 1) (σ i ^ 2) x) := by
      intro i
      unfold Landau.Velocity.gauss
      fun_prop
    have hR1 : ∀ i, Continuous (fun x : Space 1 =>
        gauss (d := 1) (τ i ^ 2) x) := by
      intro i
      unfold Landau.Velocity.gauss
      fun_prop
    have hF0 : ∀ i, Continuous (fun x : Space 1 => -(x 0) / σ i ^ 2) := by
      intro i
      fun_prop
    have hF1 : ∀ i, Continuous (fun x : Space 1 => -(x 0) / τ i ^ 2) := by
      intro i
      fun_prop
    have hp0 : ∀ x : Space 1,
        0 < AngleMix.density weight (fun i X => gauss (d := 1) (σ i ^ 2) X) x := by
      intro x
      have h := scaleMixtureDensity_pos weight σ τ 0 x hw hsum
        (by norm_num) (by norm_num)
        (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hσ i))
        (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i))
      simpa [scaleMixtureDensity, scalePath, AngleMix.density] using h
    have hp1 : ∀ x : Space 1,
        0 < AngleMix.density weight (fun i X => gauss (d := 1) (τ i ^ 2) X) x := by
      intro x
      have h := scaleMixtureDensity_pos weight σ τ 1 x hw hsum
        (by norm_num) (by norm_num)
        (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hσ i))
        (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i))
      simpa [scaleMixtureDensity, scalePath, AngleMix.density] using h
    have hS0 : Continuous (scaleMixtureScore weight σ τ 0) := by
      have h := Flex.posterior_continuous hR0 hF0 hp0
      have heq : scaleMixtureScore weight σ τ 0 =
          AngleMix.posterior weight
            (fun i x => gauss (d := 1) (σ i ^ 2) x)
            (fun i x => -(x 0) / σ i ^ 2) := by
        funext x
        simp [scaleMixtureScore, scalePath]
      rw [heq]
      exact h
    have hS1 : Continuous (scaleMixtureScore weight σ τ 1) := by
      have h := Flex.posterior_continuous hR1 hF1 hp1
      have heq : scaleMixtureScore weight σ τ 1 =
          AngleMix.posterior weight
            (fun i x => gauss (d := 1) (τ i ^ 2) x)
            (fun i x => -(x 0) / τ i ^ 2) := by
        funext x
        simp [scaleMixtureScore, scalePath]
      rw [heq]
      exact h
    have hd0 : Continuous (scaleMixtureDensity weight σ τ 0) := by
      unfold scaleMixtureDensity AngleMix.density
      exact continuous_finsetSum Finset.univ fun i hi => by
        simp only [scalePath, zero_mul, add_zero]
        change Continuous ((fun _ : Space 1 => weight i) *
          (fun x : Space 1 => gauss (d := 1) (σ i ^ 2) x))
        exact continuous_const.mul (hR0 i)
    change Continuous (fun x : Space 1 =>
      (Real.sqrt (scaleMixtureDensity weight σ τ 0 x) *
        (scaleMixtureScore weight σ τ 0 x - scaleMixtureScore weight σ τ 1 x))^2)
    exact ((Real.continuous_sqrt.comp hd0).mul (hS0.sub hS1)).pow 2
  have hLle : ∀ x : Space 1,
      (scaleMixtureRootScorePath weight σ τ x 0)^2 ≤
        ∫ q in (0:ℝ)..1, scaleMixtureEnvelope weight σ τ c (x,q) := by
    intro x
    have h := scaleMixture_root_score_endpoint_envelope weight σ τ x c hw hsum hc hσ hτ
    convert h using 1
    simp [scaleMixtureEnvelope]
  have hLint : Integrable (fun x : Space 1 =>
      (scaleMixtureRootScorePath weight σ τ x 0)^2) volume := by
    apply hR.mono' hLcont.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hLle x
  have hmono : (∫ x : Space 1, (scaleMixtureRootScorePath weight σ τ x 0)^2) ≤
      ∫ x : Space 1, ∫ q in (0:ℝ)..1,
        scaleMixtureEnvelope weight σ τ c (x,q) := integral_mono hLint hR hLle
  have hprodEq : (∫ x : Space 1,
      ∫ q in (0:ℝ)..1, scaleMixtureEnvelope weight σ τ c (x,q)) =
      ∫ p, scaleMixtureEnvelope weight σ τ c p
        ∂(volume.prod (volume.restrict (Icc (0:ℝ) 1))) := by
    calc
      _ = ∫ x : Space 1, ∫ q,
          scaleMixtureEnvelope weight σ τ c (x,q)
            ∂(volume.restrict (Icc (0:ℝ) 1)) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
          ← integral_Icc_eq_integral_Ioc]
      _ = ∫ p, scaleMixtureEnvelope weight σ τ c p
            ∂(volume.prod (volume.restrict (Icc (0:ℝ) 1))) :=
        (integral_prod _ hprod).symm
  have htotal : (∫ x : Space 1,
      ∫ q in (0:ℝ)..1, scaleMixtureEnvelope weight σ τ c (x,q)) =
      (423 / 32 : ℝ) * ∑ i, weight i * ((τ i - σ i)^2 / c^2) := by
   calc
    _ = ∫ q, ∫ x : Space 1, scaleMixtureEnvelope weight σ τ c (x,q)
          ∂volume ∂(volume.restrict (Icc (0:ℝ) 1)) := by
      calc
        _ = ∫ p, scaleMixtureEnvelope weight σ τ c p
              ∂(volume.prod (volume.restrict (Icc (0:ℝ) 1))) := hprodEq
        _ = ∫ q, ∫ x : Space 1, scaleMixtureEnvelope weight σ τ c (x,q)
              ∂volume ∂(volume.restrict (Icc (0:ℝ) 1)) := integral_prod_symm _ hprod
    _ = ∫ q, ∑ i, weight i * ((τ i - σ i)^2 / c^2) * (423 / 32 : ℝ)
          ∂(volume.restrict (Icc (0:ℝ) 1)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      have hwi : ∀ i, 0 < scalePath σ τ q i := fun i =>
        scalePath_pos σ τ q i hq.1 hq.2
          (lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hσ i))
          (lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i))
      simp_rw [scaleMixtureEnvelope]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [show (fun x : Space 1 => weight i * gauss (d := 1)
            (scalePath σ τ q i ^ 2) x * ((τ i - σ i)^2 / c^2 *
              ((x 0 / scalePath σ τ q i)^2 *
                envelope ((x 0 / scalePath σ τ q i)^2)))) =
            fun x => (weight i * ((τ i - σ i)^2 / c^2)) *
              (gauss (d := 1) (scalePath σ τ q i ^ 2) x *
                ((x 0 / scalePath σ τ q i)^2 *
                  envelope ((x 0 / scalePath σ τ q i)^2))) by
              funext x; ring]
        rw [integral_const_mul,
          scale_gauss_envelope_integral (scalePath σ τ q i) (hwi i)]
      · intro i hi
        have hbase := scale_gauss_envelope_integrable (scalePath σ τ q i) (hwi i)
        convert hbase.const_mul (weight i * ((τ i - σ i)^2 / c^2)) using 1
        funext x
        ring
    _ = (423 / 32 : ℝ) * ∑ i, weight i * ((τ i - σ i)^2 / c^2) := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      simp
      calc
        ∑ i, weight i * ((τ i - σ i)^2 / c^2) * (423 / 32 : ℝ) =
            ∑ i, (423 / 32 : ℝ) * (weight i * ((τ i - σ i)^2 / c^2)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = (423 / 32 : ℝ) * ∑ i, weight i * ((τ i - σ i)^2 / c^2) := by
          rw [← Finset.mul_sum]
  exact hmono.trans (le_of_eq htotal)

/-- The earlier finite-mixture estimate, with its original statement. -/
theorem scaleMixture_score_energy_le
    {n : ℕ} (weight σ τ : Fin n → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hc : 0 < c) (hσ : ∀ i, Real.sqrt c ≤ σ i)
    (hτ : ∀ i, Real.sqrt c ≤ τ i) :
    ∫ x : Space 1, (scaleMixtureRootScorePath weight σ τ x 0)^2 ≤
      (40 / 3 : ℝ) * ∑ i, weight i * ((τ i - σ i)^2 / c^2) := by
  refine (scaleMixture_score_energy_le_423 weight σ τ c hw hsum hc hσ hτ).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num : (423 / 32 : ℝ) ≤ 40 / 3)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
      (div_nonneg (sq_nonneg _) (sq_nonneg _)))

#print axioms scaleMixture_score_energy_le_423
#print axioms scaleMixture_score_energy_le

end Veil29
end
end Landau.Sharp
