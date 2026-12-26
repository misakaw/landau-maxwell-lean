module
public import Sharp.HeatConvex
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem exp_three_lt_square_16_div_3 :
    Real.exp 3 < (16 / 3 : ℝ) ^ 2 := by
  have h1 : Real.exp 1 < 11 / 4 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
  rw [h3]
  have hpow : Real.exp 1 ^ 3 < (11 / 4 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
  nlinarith

private theorem exp_three_halves_lt_16_div_3 :
    Real.exp (3 / 2 : ℝ) < 16 / 3 := by
  have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by
    rw [pow_two, ← Real.exp_add]
    rw [show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
  have hp := exp_three_lt_square_16_div_3
  have hpos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
  nlinarith

private theorem late_time_lower {t : ℝ} (hs : 13 / 16 ≤ scale t) :
    3 ≤ 4 * t := by
  have hu : Real.exp (-2 * t) ≤ 3 / 16 := by
    unfold scale at hs
    linarith
  have hu' : (Real.exp (2 * t))⁻¹ ≤ 3 / 16 := by
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg] at hu
    exact hu
  have he2 : 16 / 3 ≤ Real.exp (2 * t) := by
    have hm := mul_le_mul_of_nonneg_left hu' (Real.exp_pos (2 * t)).le
    rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos (2 * t)))] at hm
    nlinarith
  have htime : (3 / 2 : ℝ) < 2 * t := by
    exact Real.exp_lt_exp.mp (exp_three_halves_lt_16_div_3.trans_le he2)
  linarith

/-- Once scale reaches 13/16, the exponential heat ratio absorbs the
larger late-time factor 1 + 3/order. -/
theorem heat_late {d : ℕ} {t : ℝ} (hd : 2 ≤ d) (ht : 0 < t)
    (hs : 13 / 16 ≤ scale t) :
    heatRatio d t * (1 + 3 * (1 / order d)) ≤ (d : ℝ) / order d := by
  have hq : 0 < order d := order_pos hd
  have ht4 : 3 ≤ 4 * t := late_time_lower hs
  have harg : 0 ≤ 4 * t / order d := by positivity
  have hlin : 1 + 3 / order d ≤ 1 + 4 * t / order d := by
    have hdiv : 3 / order d ≤ (4 * t) / order d :=
      div_le_div_of_nonneg_right ht4 hq.le
    linarith
  have hexp : 1 + 4 * t / order d ≤ Real.exp (4 * t / order d) := by
    simpa [add_comm] using Real.add_one_le_exp (4 * t / order d)
  have hfac : 1 + 3 / order d ≤ Real.exp (4 * t / order d) := hlin.trans hexp
  have hexponent : -(relaxationRate d) * t + (2 * t + 2 * t) = -4 * t / order d := by
    have hden : (d : ℝ) - 1 ≠ 0 := by
      have hq' := order_pos hd
      unfold order at hq'
      linarith
    unfold relaxationRate order
    field_simp [hden]
    ring
  have hid : thermalFactor d t * Real.exp (2 * t) ^ 2 =
      Real.exp (-4 * t / order d) := by
    unfold thermalFactor
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, hexponent]
  have hprod : Real.exp (-4 * t / order d) * (1 + 3 / order d) ≤ 1 := by
    calc
      Real.exp (-4 * t / order d) * (1 + 3 / order d) ≤
          Real.exp (-4 * t / order d) * Real.exp (4 * t / order d) :=
        mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
      _ = 1 := by
        rw [← Real.exp_add, show -4 * t / order d + 4 * t / order d = 0 by ring,
          Real.exp_zero]
  unfold heatRatio
  rw [hid]
  have hdq : 0 ≤ (d : ℝ) / order d := by positivity
  calc
    (d : ℝ) / order d * Real.exp (-4 * t / order d) * (1 + 3 * (1 / order d)) =
        (d : ℝ) / order d *
          (Real.exp (-4 * t / order d) * (1 + 3 / order d)) := by ring
    _ ≤ (d : ℝ) / order d * 1 := mul_le_mul_of_nonneg_left hprod hdq
    _ = (d : ℝ) / order d := by ring

#print axioms heat_late

end
end Landau.Sharp
