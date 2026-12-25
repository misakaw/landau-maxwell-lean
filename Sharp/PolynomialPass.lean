module
public import Sharp.IntegratedScale
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


def polynomialBarrier (A B t : ℝ) : ℝ := A*scale t^2-B*scale t^3

theorem barrier_derivative (A B t : ℝ) :
    HasDerivAt (polynomialBarrier A B)
      (2*Real.exp (-2*t) * (2*A*scale t - 3*B*scale t^2)) t := by
  have hs := (((hasDerivAt_id' t).const_mul (-2)).exp.const_sub 1)
  apply (((hs.pow 2).const_mul A).sub ((hs.pow 3).const_mul B)).congr_deriv
  simp only [scale, Nat.cast_ofNat]
  ring

theorem polynomial_pass (hab : a ≤ b) (y g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hbal : ∀ x ∈ Icc a b, y x - y a = ∫ t in a..x, g t)
    {C : ℝ}
    (hstat : ∀ᵐ x : ℝ, x ∈ Icc a b → 2*(Real.exp (2*x)-1)*y x +
      (Real.exp (2*x)-1)^2 * (y x + g x/2) ≤ C + (2*A*scale x-3*B*scale x^2)) :
    scaledGap C y b - polynomialBarrier A B b ≤
      scaledGap C y a - polynomialBarrier A B a := by
  obtain ⟨hy,hd⟩ := balance_derivative hab y g hg hbal
  have hc : ContDiffOn ℝ 1 (polynomialBarrier A B) (uIcc a b) := by
    unfold polynomialBarrier scale;fun_prop
  have hw := (scaledGap_ac (C := C) hy).sub hc.absolutelyContinuousOnInterval
  let f := fun x => scaledGap C y x - polynomialBarrier A B x
  have he : 0 ≤ ∫ x in a..b, -deriv f x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hy.ae_differentiableAt,hd,hstat] with x hx hd' hs hI
    have hx' := (hx (by simpa [uIcc_of_le hab] using hI)).hasDerivAt
    rw [hd' hI] at hx'
    change 0 ≤ -deriv f x
    rw [show deriv f x = _ from ((scaledGap_derivative (C := C) hx').sub
      (barrier_derivative A B x)).deriv,← mul_sub]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith only [hs hI]))
  have hh : AbsolutelyContinuousOnInterval f a b := hw
  rw [intervalIntegral.integral_neg,hh.integral_deriv_eq_sub] at he
  exact sub_nonpos.mp (neg_nonneg.mp he)

#print axioms polynomial_pass

end
end Landau.Sharp
