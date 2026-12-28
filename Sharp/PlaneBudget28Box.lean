module
public import Sharp.PlaneBudget28Linear

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false

namespace PlaneAxis

theorem physical_remTime_reconstruct {t x : ℝ} (hx : x ≠ 0) :
    remTime x ((t-x)/x^2) = t := by
  unfold remTime
  field_simp
  ring

theorem physical_rescaleK {t x : ℝ} (hx : x ≠ 0)
    (hH : remH x ((t-x)/x^2) ≠ 0) :
    rescaleK x ((t-x)/x^2) = x/t := by
  rw [rescaleK_eq x ((t-x)/x^2) hx hH, physical_remTime_reconstruct hx]

/-- The exact logarithmic remainder coordinate stays in the rectangle used by
the rational certificates when `x=1-exp(-t)` and `x≤3/25`. -/
theorem physical_remainder_box {t x : ℝ} (ht : 0 < t)
    (hx : x = 1-Real.exp (-t)) (hxu : x ≤ 3/25) :
    1/2 ≤ (t-x)/x^2 ∧ (t-x)/x^2 ≤ 11/20 := by
  have hxpos : 0 < x := by
    rw [hx]
    have he : Real.exp (-t) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  have hxlt : x < 1 := by linarith
  have hlog : Real.log (1-x) = -t := by
    rw [hx]
    rw [show 1-(1-Real.exp (-t)) = Real.exp (-t) by ring, Real.log_exp]
  have habsx : |x| < 1 := by rw [abs_of_pos hxpos]; exact hxlt
  have hser := Real.abs_log_sub_add_sum_range_le habsx 4
  have hsum : (∑ i ∈ Finset.range 4, x^(i+1)/(i+1:ℝ)) =
      x+x^2/2+x^3/3+x^4/4 := by norm_num [Finset.sum_range_succ]
  rw [hsum,hlog] at hser
  have hser' : |x+x^2/2+x^3/3+x^4/4-t| ≤ x^5/(1-x) := by
    simpa [abs_of_pos hxpos, sub_eq_add_neg] using hser
  have herrlo : x+x^2/2+x^3/3+x^4/4-x^5/(1-x) ≤ t := by
    have hh := (abs_le.mp hser').2
    linarith
  have herrhi : t ≤ x+x^2/2+x^3/3+x^4/4+x^5/(1-x) := by
    have hh := (abs_le.mp hser').1
    linarith
  have hratio : x^2/(1-x) ≤ 1/50 := by
    have hden : 22/25 ≤ 1-x := by linarith
    have hpow : x^2 ≤ (3/25:ℝ)^2 := by nlinarith [sq_nonneg (x-3/25)]
    calc
      x^2/(1-x) ≤ (3/25:ℝ)^2/(22/25) := by
        exact div_le_div₀ (sq_nonneg _) hpow (by norm_num) hden
      _ ≤ 1/50 := by norm_num
  have htail : x^3/(1-x) ≤ 1/500 := by
    have hden : 22/25 ≤ 1-x := by linarith
    have hpow : x^3 ≤ (3/25:ℝ)^3 := by
      exact pow_le_pow_left₀ (by positivity) hxu 3
    calc
      x^3/(1-x) ≤ (3/25:ℝ)^3/(22/25) := by
        exact div_le_div₀ (by positivity) hpow (by norm_num) hden
      _ ≤ 1/500 := by norm_num
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hxpos)]
    have herr : x^5/(1-x) = x^3*(x^2/(1-x)) := by field_simp
    rw [herr] at herrlo
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxpos.le)]
  · rw [div_le_iff₀ (sq_pos_of_pos hxpos)]
    have herr : x^5/(1-x) = x^2*(x^3/(1-x)) := by field_simp
    rw [herr] at herrhi
    have hxthird : x/3 ≤ 1/25 := by nlinarith
    have hxfourth : x^2/4 ≤ 9/2500 := by nlinarith [sq_nonneg x]
    nlinarith

theorem physical_remainder_box_smalltime {t : ℝ} (ht : 0 < t)
    (htsmall : t ≤ 3/25) :
    1/2 ≤ (t-(1-Real.exp (-t)))/(1-Real.exp (-t))^2 ∧
      (t-(1-Real.exp (-t)))/(1-Real.exp (-t))^2 ≤ 11/20 := by
  have hchi : 1-Real.exp (-t) ≤ t := by
    have h := Real.add_one_le_exp (-t)
    linarith
  exact physical_remainder_box ht rfl (hchi.trans htsmall)

end PlaneAxis
end
end Landau.Sharp
