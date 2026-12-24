module

public import Landau.ConstantFields
public import Mathlib.Probability.Distributions.Gaussian.Basic

@[expose] public section

/-! Gaussianity of every scalar observation of a linear combination
of simultaneous Brownian increments, including zero variance. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable [NeZero d]
open scoped NNReal

namespace Experiment
variable (E : Experiment d)

theorem phase_meas (u : Axis d → ℝ) (s t : ℝ) : Measurable (phaseIncrement u E.brown s t) := by
  unfold phaseIncrement
  exact Finset.measurable_sum _ fun a _ =>
    measurable_const.mul ((E.brown_meas _ _).sub (E.brown_meas _ _))

theorem phase_char (u : Axis d → ℝ) (hs : 0 ≤ s) (ht : s ≤ t) (r : ℝ) :
    charFun (E.P.map (phaseIncrement u E.brown s t)) r =
      (Real.exp (-(t-s)/2 * (r^2 * ∑ i, u i ^ 2)) : ℂ) := by
  let X := phaseIncrement u E.brown s t
  let F : ℝ → ℂ := fun x => Complex.exp (((r*x : ℝ) : ℂ) * Complex.I)
  have hf : Continuous F := by unfold F; fun_prop
  have hx : Measurable X := E.phase_meas u s t
  have hi : Integrable (fun w => F (X w)) E.P :=
    Integrable.of_bound (hf.measurable.comp hx).aestronglyMeasurable 1
      (ae_of_all _ fun w => by simp only [F,Complex.norm_exp_ofReal_mul_I,le_refl])
  have h := E.joint_char (Cylinder.const 1) (Known.constant 1 s)
    (C := 1) (fun _ => by simp) hs ht (fun i => r*u i)
  have he (w : Records d) :
      phaseIncrement (fun i => r*u i) E.brown s t w = r * X w := by
    simp only [phaseIncrement,X,Finset.mul_sum,mul_assoc]
  simp only [he,one_mul,integral_const,probReal_univ,one_smul,mul_pow,← Finset.mul_sum] at h
  rw [charFun_apply_real]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_map hx.aemeasurable hf.aestronglyMeasurable]
  refine Complex.ext ?_ ?_
  · have ha : (∫ w, F (X w) ∂E.P).re = _ := (integral_re hi).symm
    rw [ha,Complex.ofReal_re]
    exact (show (∫ w, (F (X w)).re ∂E.P) = _ by
      simp only [F,Complex.exp_ofReal_mul_I_re]
      exact h.1)
  · have ha : (∫ w, F (X w) ∂E.P).im = _ := (integral_im hi).symm
    rw [ha,Complex.ofReal_im]
    exact (show (∫ w, (F (X w)).im ∂E.P) = _ by
      simp only [F,Complex.exp_ofReal_mul_I_im]
      exact h.2)

theorem phase_gaussian (u : Axis d → ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    E.P.map (phaseIncrement u E.brown s t) =
      gaussianReal 0 ((t-s) * ∑ i, u i ^ 2).toNNReal := by
  apply Measure.ext_of_charFun
  funext r
  have hv : 0 ≤ (t-s) * ∑ i, u i ^ 2 := mul_nonneg (sub_nonneg.mpr ht)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [E.phase_char u hs ht,charFun_gaussianReal,Complex.ofReal_exp,Real.coe_toNNReal _ hv]
  congr 1
  push_cast
  ring

theorem linear_gaussian {Y : Records d → Space d} (hm : Measurable Y)
    (A : Axis d → Space d) (hs : 0 ≤ s) (ht : s ≤ t)
    (h : Y =ᵐ[E.P] fun w => ∑ a, (E.brown a t w - E.brown a s w) • A a)
    (L : Space d →L[ℝ] ℝ) :
    (E.P.map Y).map L = gaussianReal 0 ((t-s) * ∑ i, L (A i) ^ 2).toNNReal := by
  rw [Measure.map_map L.continuous.measurable hm,← E.phase_gaussian (fun i => L (A i)) hs ht]
  apply Measure.map_congr
  filter_upwards [h] with w hw
  simp only [Function.comp_apply,hw,map_sum,map_smul,smul_eq_mul,phaseIncrement]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Experiment

end
end Landau.Velocity.Walk
