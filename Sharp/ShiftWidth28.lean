module
public import Sharp.ShiftMotion28Bridge
public import Sharp.ClockSpread
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


theorem thermal_split (hd : 2 ≤ d) (t : ℝ) :
    thermalFactor d t = Real.exp (-2*t)^2 * Real.exp (-4*t/order d) := by
  have hq := order_pos hd
  rw [thermalFactor, sq,← Real.exp_add,← Real.exp_add]
  congr 1
  unfold relaxationRate
  field_simp
  unfold order
  ring

theorem loss_bounds (hd : 2 ≤ d) (ht : 0 ≤ t) :
    1 - Real.exp (-2*t)^2 ≤ order d*(1-Real.exp (-4*t/order d)) ∧
    order d*(1-Real.exp (-4*t/order d)) ≤ 4*t := by
  have hq := order_pos hd
  have hn : ((d-1:ℕ):ℝ) = order d := by
    rw [Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one,order]
  have ha : Real.exp (-4*t/order d) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hq.le)
  have hl := one_sub_pow_le_mul (Real.exp_pos _).le ha (d-1)
  rw [← Real.exp_natCast_mul,hn,mul_div_cancel₀ _ hq.ne',
    show -4*t = -2*t + -2*t by ring,Real.exp_add,← sq] at hl
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-4*t/order d)) hq.le
  rw [mul_add,mul_div_cancel₀ _ hq.ne'] at hh
  exact ⟨by convert hl using 1; ring_nf,by linarith only [hh]⟩

theorem width_charges (hd : 2 ≤ d) (ht : 0 < t) :
    1 + order d*thermalFactor d t - d*Real.exp (-2*t)^2 ≤ 4*scale t^2 ∧
    order d*(Real.exp (-2*t)^2-thermalFactor d t) ≤ 2*scale t := by
  obtain ⟨hl,hu⟩ := loss_bounds hd ht.le
  have he := (Real.exp_pos (-2*t)).le
  have h₁ : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq : (d:ℝ) = order d + 1 := by unfold order; ring
  have hb := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*t)) he
  rw [add_mul] at hb
  rw [← Real.exp_add,show 2*t + -2*t = 0 by ring,Real.exp_zero] at hb
  rw [thermal_split hd t]
  unfold scale
  constructor
  · calc
      _ ≤ (1-Real.exp (-2*t)^2)^2 := by
        nth_rw 1 [hq]
        nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (Real.exp (-2*t)))]
      _ ≤ _ := by
        have hp : (1+Real.exp (-2*t))^2 ≤ 4 := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (1-Real.exp (-2*t)))]
  · have hh := mul_le_mul_of_nonneg_left hu (sq_nonneg (Real.exp (-2*t)))
    have hk := mul_le_mul_of_nonneg_right (show Real.exp (-2*t)^2 ≤ Real.exp (-2*t) by
      nlinarith) ht.le
    nlinarith only [hb,hh,hk]

#print axioms width_charges

end Shift

end
end Landau.Sharp
