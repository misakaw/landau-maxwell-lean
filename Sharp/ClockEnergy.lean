module
public import Sharp.ClockIntegrand
public import Sharp.ClockTrace
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


theorem clockRootD_square (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hr : 0 < r) (i : Fin d) :
    (clockRootD μ i t r)^2 = (relaxationRate d*r)^2/4 *
      ((1-prescribed μ (t*r) i)^2/prescribed μ (t*r) i) := by
  have hr' : driftRate (prescribed μ (t*r)) (order d) i =
      relaxationRate d*(1-prescribed μ (t*r) i) := by
    unfold driftRate relaxationRate
    ring
  rw [clockRootD,hr',clockRoot,div_pow,mul_pow (2:ℝ),
    Real.sq_sqrt (prescribed_strict hd hs (mul_pos ht hr) i).le]
  ring

theorem clockRootD_sum (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hr : 0 ≤ r) :
    2*t*∑ i, (clockRootD μ i t r)^2 ≤
      relaxationRate d*r/2*thermalFactor d (t*r) := by
  rcases hr.eq_or_lt with h|h
  · simp [← h,clockRootD]
  simp_rw [clockRootD_square hd hs ht h,← Finset.mul_sum]
  have hp := clock_trace_decay hd hs (mul_pos ht h)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp
    (div_nonneg (mul_nonneg (relaxationRate_pos hd).le h.le) (by norm_num)) :
      relaxationRate d*r/2 * (relaxationRate d*(t*r)*clockTrace (prescribed μ (t*r))) ≤ _)
  unfold clockTrace
  ring

def clockEnvelope (d : ℕ) (t x : ℝ) :=
  Real.exp (2*t*(x-1))*((d:ℝ)/t) + relaxationRate d*x/2*Real.exp (-2*t)

theorem clockEnergy_le (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hr : 0 ≤ r) :
    clockEnergy μ t r ≤ clockEnvelope d t r := by
  unfold clockEnergy clockEnvelope
  rw [mul_add]
  apply add_le_add le_rfl
  have he : Real.exp (2*t*(r-1)) * thermalFactor d (t*r) ≤ Real.exp (-2*t) := by
    rw [thermalFactor,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right ((show (2:ℝ) ≤ 4 by norm_num).trans
        (relaxationRate_ge_four hd)) (mul_nonneg ht.le hr)])
  refine (mul_le_mul_of_nonneg_left (clockRootD_sum hd hs ht hr) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he
    (div_nonneg (mul_nonneg (relaxationRate_pos hd).le hr) (by norm_num))

def clockCap (d : ℕ) (t : ℝ) :=
  (d:ℝ)*(1-Real.exp (-2*t))/(2*t^2) + (d:ℝ)/order d*Real.exp (-2*t)

theorem clockEnergy_int (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) :
    IntervalIntegrable (clockEnergy μ t) volume 0 1 := by
  have h := ((ClockJet.kernel hd hs).cm.line ht ht).neg
  simpa only [Pi.neg_def,ClockJet.kernel_m hd hs ht,neg_neg] using h

theorem clockSpeedSq_le (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) :
    clockSpeedSq μ t ≤ clockCap d t := by
  let F := fun x => Real.exp (2*t*(x-1)) * ((d:ℝ)/(2*t^2)) +
    x^2 * (relaxationRate d/4 * Real.exp (-2*t))
  have hf (x : ℝ) : HasDerivAt F (clockEnvelope d t x) x := by
    have h₁ := (((hasDerivAt_id' x).sub_const 1).const_mul (2*t)).exp
    refine ((h₁.mul_const ((d:ℝ)/(2*t^2))).add (((hasDerivAt_id' x).pow 2).mul_const
      (relaxationRate d/4 * Real.exp (-2*t)))).congr_deriv ?_
    unfold clockEnvelope
    field_simp
    ring
  have hi : IntervalIntegrable (clockEnvelope d t) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold clockEnvelope; fun_prop) _ _
  refine (intervalIntegral.integral_mono_on zero_le_one (clockEnergy_int hd hs ht) hi
    (fun _ hx => clockEnergy_le hd hs ht hx.1)).trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) hi]
  simp only [F,clockCap,sub_self,mul_zero,Real.exp_zero,one_mul,one_pow,
    zero_sub,mul_neg_one,← neg_mul,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
  unfold relaxationRate
  ring

#print axioms clockRootD_sum
#print axioms clockSpeedSq_le

end
end Landau.Sharp
