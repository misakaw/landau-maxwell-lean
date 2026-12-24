module

public import Landau.PositiveTime
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

/-! Weak convergence of Gaussian regularizations of a probability measure.
No density or finite moment of the starting measure is needed. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {f : Space d → ℝ} {C L p B : ℝ}

variable {μ : Measure (Space d)} [IsProbabilityMeasure μ] {s : ℝ}

def pushTest (φ : BoundedContinuousFunction (Space d) ℝ) (r s : ℝ)
    (z : Space d × Space d) := gauss 1 z.2 * φ (r • z.1 + Real.sqrt s • z.2)

theorem pushTest_integrable (φ : BoundedContinuousFunction (Space d) ℝ) (r s : ℝ) :
    Integrable (pushTest φ r s) (μ.prod volume) := by
  have hi := ((Mean.const (μ := μ) 1).product (mean_gauss d zero_lt_one)).integrable
  have hc : Continuous (pushTest φ r s) := by
    have hφ := φ.continuous
    unfold pushTest
    exact ((smooth_gauss _).continuous.comp continuous_snd).mul (hφ.comp (by fun_prop))
  apply (hi.mul_const ‖φ‖).mono' hc.aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  dsimp only [pushTest]
  rw [one_mul,norm_mul,Real.norm_eq_abs,abs_of_pos (gauss_pos _ zero_lt_one)]
  exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (gauss_pos _ zero_lt_one).le

theorem pushTest_pair (φ : BoundedContinuousFunction (Space d) ℝ) (r : ℝ) (hs : 0 < s) :
    (∫ x, φ x ∂densityMeasure (mix μ r s)) =
      ∫ z, pushTest φ r s z ∂μ.prod volume := by
  let G (z : Space d × Space d) := kernel r s z.2 z.1 * φ z.2
  have hi := ((Mean.const (μ := μ) 1).shift (mean_gauss d hs) r).integrable
  have hg : Integrable G (μ.prod volume) := by
    have hc : Continuous G := by
      unfold G kernel
      exact ((smooth_gauss _).continuous.comp (by fun_prop)).mul
        (φ.continuous.comp continuous_snd)
    refine (hi.mul_const ‖φ‖).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    dsimp only [G,kernel]
    rw [one_mul,norm_mul,Real.norm_eq_abs,abs_of_pos (gauss_pos _ hs)]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (gauss_pos _ hs).le
  rw [(density_mix r hs).integral_formula,
    integral_prod _ (pushTest_integrable (μ := μ) φ r s)]
  calc
    _ = ∫ z, G z ∂μ.prod volume := by
      rw [integral_prod_symm _ hg]
      exact integral_congr_ae (ae_of_all _ fun x =>
        (integral_mul_const (φ x) (fun y => kernel r s x y)).symm)
    _ = _ := by
      rw [integral_prod _ hg]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [G,kernel,pushTest]
      rw [← integral_add_left_eq_self (fun x => gauss s (x-r • y) * φ x) (r • y)]
      simp only [add_sub_cancel_left]
      exact gaussian_substitution hs (fun z => φ (r • y + z))

theorem pushTest_zero (φ : BoundedContinuousFunction (Space d) ℝ) :
    (∫ z, pushTest φ 1 0 z ∂μ.prod volume) = ∫ x, φ x ∂μ := by
  rw [integral_prod _ (pushTest_integrable φ 1 0)]
  simp only [pushTest,Real.sqrt_zero,zero_smul,one_smul,add_zero,integral_mul_const,
    integral_gauss d zero_lt_one,one_mul]

theorem mix_pair_tendsto (φ : BoundedContinuousFunction (Space d) ℝ) :
    Tendsto (fun n => ∫ x, φ x ∂densityMeasure (mix μ (regR n) (regS n))) atTop
      (𝓝 (∫ x, φ x ∂μ)) := by
  have he (n : ℕ) := pushTest_pair (μ := μ) φ (regR n) (rescaling_reg n).2.1
  simp_rw [he,← pushTest_zero (μ := μ) φ]
  have hi := ((Mean.const (μ := μ) 1).product (mean_gauss d zero_lt_one)).integrable
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (pushTest_integrable (μ := μ) φ (regR n) (regS n)).aestronglyMeasurable)
    (hi.mul_const ‖φ‖) ?_ ?_
  · intro n
    refine ae_of_all _ fun z => ?_
    dsimp only [pushTest]
    rw [one_mul,norm_mul,Real.norm_eq_abs,abs_of_pos (gauss_pos _ zero_lt_one)]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (gauss_pos _ zero_lt_one).le
  · refine ae_of_all _ fun z => ?_
    have hh : Continuous (fun p : ℝ × ℝ => pushTest φ p.1 p.2 z) := by
      unfold pushTest
      exact continuous_const.mul (φ.continuous.comp (by fun_prop))
    exact (hh.tendsto (1,0)).comp (tendsto_regR.prodMk_nhds tendsto_regS)

def probOf (μ : Measure (Space d)) [IsProbabilityMeasure μ] : ProbabilityMeasure (Space d) :=
  ⟨μ,inferInstance⟩

def mixProb (μ : Measure (Space d)) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityMeasure (Space d) :=
  ⟨densityMeasure (mix μ (regR n) (regS n)),by
    have hs := (rescaling_reg n).2.1
    rw [← densityOf_logMix (μ := μ) _ hs]
    exact prob_logMix μ _ hs⟩

theorem mixProb_limit (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    Tendsto (mixProb μ) atTop (𝓝 (probOf μ)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (fun φ => mix_pair_tendsto φ)

theorem eq_of_mix_eq {ν : Measure (Space d)} [IsProbabilityMeasure ν]
    (h : ∀ n, mix μ (regR n) (regS n) = mix ν (regR n) (regS n)) : μ = ν := by
  have he : mixProb μ = mixProb ν := by
    funext n
    apply Subtype.ext
    exact congrArg densityMeasure (h n)
  have hl := mixProb_limit μ
  rw [he] at hl
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hl (mixProb_limit ν))

end
end Landau.Velocity
