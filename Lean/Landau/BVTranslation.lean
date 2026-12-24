module

public import Landau.AtomBV

@[expose] public section

/-! A quantitative L¹ translation bound for smooth densities, obtained
by integrating the derivative along the segment of translation. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {d : ℕ} {C : ℝ} {f : Space d → ℝ}

theorem BVBound.derivative_integrable (h : BVBound f C) :
    Integrable (fun x => ‖fderiv ℝ f x‖) ∧ (∫ x, ‖fderiv ℝ f x‖) ≤ d*C := by
  have hi : Integrable (fun x => ∑ i, |D i f x|) :=
    integrable_finsetSum _ (fun i _ => (h.der i).abs)
  have hc := (h.smooth.continuous_fderiv (by simp)).norm
  have hu := hi.mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [norm_norm]; exact norm_fderiv_bound _ _)
  refine ⟨hu,(integral_mono hu hi (norm_fderiv_bound _)).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h.der i).abs)]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.bound i)).trans_eq (by simp)

theorem segment_bound (hf : ContDiff ℝ ∞ f) (x y : Space d) :
    |f (x+y) - f x| ≤ ∫ t in Icc (0:ℝ) 1, ‖fderiv ℝ f (x+t • y)‖ * ‖y‖ := by
  let F := fun t : ℝ => fderiv ℝ f (x+t • y) y
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (x+s • y)) (F t) t := by
    have hy : HasDerivAt (fun s : ℝ => x+s • y) y t := by
      simpa using ((hasDerivAt_id' t).smul_const y).const_add x
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hy
  have hc : Continuous (fun t : ℝ => fderiv ℝ f (x+t • y)) :=
    (hf.continuous_fderiv (by simp)).comp (by fun_prop)
  have hF : Continuous F := hc.clm_apply continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) (hF.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,one_smul,zero_smul,
    add_zero] at he
  rw [← he,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le
    ((hc.norm.mul (continuous_const (y := ‖y‖))).integrableOn_Icc)
    (ae_of_all _ fun t => (fderiv ℝ f (x+t • y)).le_opNorm y)

theorem BVBound.translate (h : BVBound f C) (y : Space d) :
    (∫ x, |f (x+y) - f x|) ≤ d*C*‖y‖ := by
  let g := fun x : Space d => ‖fderiv ℝ f x‖ * ‖y‖
  let m := volume.restrict (Icc (0:ℝ) 1)
  let F := fun (t : ℝ) (x : Space d) => g (x+t • y)
  have hg : Continuous g := (h.smooth.continuous_fderiv (by simp)).norm.mul continuous_const
  have hc : Continuous (Function.uncurry F) := hg.comp (by fun_prop)
  obtain ⟨hi,hb⟩ := h.derivative_integrable
  have hj : Integrable g := hi.mul_const _
  have hu : Integrable (Function.uncurry F) (m.prod volume) := by
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun t => hj.comp_add_right (t • y)),?_⟩
    simp only [Function.uncurry,F,integral_add_right_eq_self (fun x => ‖g x‖)]
    exact integrable_const _
  have ha := ((h.integrable.comp_add_right y).sub' h.integrable).abs
  refine (integral_mono ha hu.integral_prod_right (fun x => segment_bound h.smooth x y)).trans ?_
  change (∫ x, ∫ t, F t x ∂m) ≤ _
  rw [← integral_integral_swap hu]
  simp only [F,integral_add_right_eq_self g,integral_const,smul_eq_mul,m,
    Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,
    ENNReal.toReal_one,one_mul,g,integral_mul_const]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end
end Landau.Velocity
