module
public import Sharp.ChordEnvelopes
public import Sharp.ClockSpread
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Small

def axisGap (d : ℕ) (t : ℝ) := Real.exp (-2*t)^2 - thermalFactor d t

def axisVar (d : ℕ) (t : ℝ) :=
  1 + order d * thermalFactor d t - (d:ℝ) * Real.exp (-2*t)^2

def axisRate (d : ℕ) (t : ℝ) :=
  relaxationRate d / 2 * thermalFactor d t - 2*Real.exp (-2*t)^2

theorem rate_q (hd : 2 ≤ d) : relaxationRate d * order d = 4 * (d:ℝ) :=
  div_mul_cancel₀ _ (order_pos hd).ne'

theorem rate_diff (hd : 2 ≤ d) : relaxationRate d - 4 = 4/order d := by
  have := order_pos hd
  unfold relaxationRate
  field_simp
  unfold order
  ring

theorem axisGap_ode (d : ℕ) (t : ℝ) : HasDerivAt (axisGap d) (2*axisRate d t) t := by
  apply (((((hasDerivAt_id' t).const_mul (-2)).exp).pow 2).sub
    (Chord.thermal_ode d t)).congr_deriv
  unfold axisRate
  norm_num
  ring

theorem axisVar_ode (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (axisVar d) (4*(d:ℝ)*axisGap d t) t := by
  apply ((((Chord.thermal_ode d t).const_mul (order d)).const_add 1).sub
    (((((hasDerivAt_id' t).const_mul (-2)).exp).pow 2).const_mul (d:ℝ))).congr_deriv
  unfold axisGap
  norm_num
  linear_combination -thermalFactor d t * rate_q hd

theorem gap_slope (hd : 2 ≤ d) :
    Tendsto (fun t => axisGap d t/t) (𝓝[>] (0:ℝ)) (𝓝 (4/order d)) := by
  apply Chord.first_limit (by simp [axisGap,thermalFactor])
  apply (axisGap_ode d 0).congr_deriv
  simp only [axisRate,thermalFactor,mul_zero,Real.exp_zero,mul_one,one_pow]
  linarith only [rate_diff hd]

theorem var_slope (hd : 2 ≤ d) :
    Tendsto (fun t => axisVar d t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (2*relaxationRate d)) := by
  apply Chord.quadratic_limit (g := fun t => 4*(d:ℝ)*axisGap d t) _ (axisVar_ode hd)
  · simp [axisGap,thermalFactor]
  · apply ((axisGap_ode d 0).const_mul (4*(d:ℝ))).congr_deriv
    simp only [axisRate,thermalFactor,mul_zero,Real.exp_zero,mul_one,one_pow]
    have he : 4*(d:ℝ)/order d = relaxationRate d := rfl
    linear_combination (4*(d:ℝ)) * rate_diff hd + 4 * he
  simp [axisVar,thermalFactor,order]

theorem var_expand (hd : 2 ≤ d) (μ : Measure (Space d)) (i : Fin d) (t : ℝ) :
    clockVar μ t i = axisVar d t + order d*diffusivity μ i * axisGap d t := by
  unfold clockVar clockTemp axisVar axisGap diffusivity
  rw [mul_div_cancel₀ _ (order_pos hd).ne']
  unfold order
  ring

theorem half_expand (hd : 2 ≤ d) (μ : Measure (Space d)) (i : Fin d) (t : ℝ) :
    clockVarHalf μ t i = 2*(d:ℝ)*axisGap d t + order d*diffusivity μ i * axisRate d t := by
  unfold clockVarHalf clockTemp axisRate axisGap diffusivity
  rw [mul_div_cancel₀ _ (order_pos hd).ne']
  have h := rate_q hd
  unfold order at h
  linear_combination -thermalFactor d t/2 * h

#print axioms var_slope
#print axioms half_expand

end Small

end
end Landau.Sharp
