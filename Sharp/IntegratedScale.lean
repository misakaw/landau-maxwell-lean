module
public import Sharp.IsotropicCap
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


/-- The multiplier vanishes at the singular endpoint. -/
def scaledGap (C : ℝ) (y : ℝ → ℝ) (t : ℝ) :=
  scale t * ((Real.exp (2*t)-1)*y t - C)

theorem scaledGap_derivative {C t : ℝ} {y : ℝ → ℝ} {g : ℝ} (hy : HasDerivAt y g t) :
    HasDerivAt (scaledGap C y)
      (2 * Real.exp (-2*t) * (2*(Real.exp (2*t)-1)*y t - C +
        (Real.exp (2*t)-1)^2 * (y t + g/2))) t := by
  have h := (((hasDerivAt_id' t).const_mul (-2)).exp.const_sub 1).mul
    (((((hasDerivAt_id' t).const_mul 2).exp.sub_const 1).mul hy).sub_const C)
  apply h.congr_deriv
  have he : 0 < Real.exp (2*t) := Real.exp_pos _
  simp only [Pi.mul_apply,neg_mul,Real.exp_neg]
  field_simp
  ring

theorem scaledGap_ac {a b C : ℝ} {y : ℝ → ℝ}
    (hy : AbsolutelyContinuousOnInterval y a b) :
    AbsolutelyContinuousOnInterval (scaledGap C y) a b := by
  have h₁ : ContDiffOn ℝ 1 scale (uIcc a b) := by unfold scale; fun_prop
  have h₂ : ContDiffOn ℝ 1 (fun t : ℝ => Real.exp (2*t)-1) (uIcc a b) := by fun_prop
  have h₃ : ContDiffOn ℝ 1 (fun _ : ℝ => C) (uIcc a b) := contDiffOn_const
  exact h₁.absolutelyContinuousOnInterval.mul
    ((h₂.absolutelyContinuousOnInterval.mul hy).sub h₃.absolutelyContinuousOnInterval)

/-- Work with an integral balance. No pointwise differentiability of
the actual unsmoothed Fisher information is used. -/
theorem integrated_scaled {a b C : ℝ} (hab : a ≤ b) (y g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hbal : ∀ x ∈ Icc a b, y x - y a = ∫ t in a..x, g t)
    (hstat : ∀ᵐ x : ℝ, x ∈ Icc a b → 2*(Real.exp (2*x)-1)*y x +
      (Real.exp (2*x)-1)^2 * (y x + g x/2) ≤ C) :
    scaledGap C y b ≤ scaledGap C y a := by
  obtain ⟨hy,hd⟩ := balance_derivative hab y g hg hbal
  have hw := scaledGap_ac (C := C) hy
  have he : 0 ≤ ∫ x in a..b, -deriv (scaledGap C y) x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hy.ae_differentiableAt,hd,hstat] with x hx hd' hs hI
    have hx' := (hx (by simpa [uIcc_of_le hab] using hI)).hasDerivAt
    rw [hd' hI] at hx'
    change 0 ≤ -deriv (scaledGap C y) x
    rw [(scaledGap_derivative (C := C) hx').deriv]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith only [hs hI]))
  rw [intervalIntegral.integral_neg,hw.integral_deriv_eq_sub] at he
  linarith

#print axioms scaledGap_derivative
#print axioms integrated_scaled
end
end Landau.Sharp
