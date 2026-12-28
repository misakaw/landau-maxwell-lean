module
public import Sharp.TagHeatAverage
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {φ : Space d → ℝ} {F : Space d → Space d → ℝ} {C : ℝ}

theorem tag_gaussian_bound_int (d : ℕ) (C : ℝ) :
    Integrable (fun z : Space d => gauss 1 z * (C*(1+r2 z))) volume := by
  have h := ((mean_gauss d zero_lt_one).add
    (Mean.univ fun i : Fin d => mean_gauss_pair i i zero_lt_one)).scale C
  refine h.integrable.congr (ae_of_all _ fun z => ?_)
  simp only [r2,← Finset.sum_mul,← sq]
  ring

variable [IsProbabilityMeasure μ]

theorem tag_gauss_function (hb : 0 < b) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    pairing (law (logMix μ 1 b)) φ =
      ∫ z, gauss 1 z * pairing μ (fun y => φ (y+Real.sqrt b • z)) := by
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuous hφ
  let f := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ K hK
  have h := pushTest_pair (μ := μ) f 1 hb
  rw [← densityOf_logMix _ hb,integral_prod_symm _ (pushTest_integrable (μ := μ) f 1 b)] at h
  refine h.trans ?_
  simp only [pushTest,one_smul,integral_const_mul]
  rfl

theorem tag_heat_integrable (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hf : Continuous (Function.uncurry F)) (hF : ∀ y z, |F y z| ≤ C*(1+r2 z)) :
    Integrable (fun w : Space d × Space d => gauss 1 w.2 * F w.1 w.2)
      (μ.prod volume) := by
  let B := fun z : Space d => gauss 1 z * (C*(1+r2 z))
  have hi : Mean volume (∫ z, B z) B := ⟨tag_gaussian_bound_int d C,rfl⟩
  have h := (Mean.const (μ := μ) 1).product hi
  refine h.integrable.mono' (((smooth_gauss 1).continuous.comp continuous_snd).mul
    hf).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  simp only [B,norm_mul,Real.norm_eq_abs,abs_of_pos (gauss_pos _ zero_lt_one),one_mul]
  exact mul_le_mul_of_nonneg_left (hF _ _) (gauss_pos _ zero_lt_one).le

theorem tag_heat_fubini (hb : 0 < b) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hf : Continuous (Function.uncurry F)) (hF : ∀ y z, |F y z| ≤ C*(1+r2 z))
    (he : ∀ y, (∫ z, gauss 1 z * F y z) =
      ∫ z, gauss 1 z * φ (y+Real.sqrt b • z)) :
    (∫ z, gauss 1 z * pairing μ (fun y => F y z)) = pairing (law (logMix μ 1 b)) φ := by
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuous hφ
  let f := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ K hK
  have h := pushTest_pair (μ := μ) f 1 hb
  rw [← densityOf_logMix _ hb,integral_prod _ (pushTest_integrable (μ := μ) f 1 b)] at h
  have hi := tag_heat_integrable μ hf hF
  refine Eq.trans ?_ h.symm
  refine Eq.trans ?_ (Eq.trans (integral_prod _ hi) ?_)
  · rw [integral_prod_symm _ hi]
    simp only [pairing,integral_const_mul]
  simp only [he,pushTest,one_smul]
  rfl

#print axioms tag_gaussian_bound_int
#print axioms tag_heat_fubini

end
end Landau.Sharp
