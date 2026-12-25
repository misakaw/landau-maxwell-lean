module
public import Sharp.AxisBudget
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ : ℝ}

def uniformTime := Real.log 10 / 2

theorem uniformTime_half : 1/2 ≤ uniformTime := by
  have hh : Real.exp 1 ≤ Real.exp (Real.log 10) := by
    rw [Real.exp_log (by norm_num : (0:ℝ) < 10)]
    linarith only [Real.exp_one_lt_three]
  unfold uniformTime
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mp hh) (by norm_num)

theorem uniformTime_pos : 0 < uniformTime :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) uniformTime_half

theorem uniform_factor (hd : 2 ≤ d) (ht : uniformTime ≤ t) :
    ((d:ℝ)/order d)^2 * (thermalFactor d t * Real.exp (2*t)^2) ≤ 1 := by
  let q := order d
  have hq : 0 < q := order_pos hd
  have hn : (d:ℝ)/q = 1+1/q := by field_simp; unfold q order; ring
  have h₁ : (d:ℝ)/q ≤ Real.exp (2*t/q) := by
    rw [hn]
    linarith only [Real.add_one_le_exp (2*t/q),div_le_div_of_nonneg_right
      (show 1 ≤ 2*t by linarith only [uniformTime_half,ht]) hq.le]
  have h₂ := pow_le_pow_left₀ (show 0 ≤ (d:ℝ)/q by positivity) h₁ 2
  have h₃ : thermalFactor d t * Real.exp (2*t)^2 * Real.exp (2*t/q)^2 = 1 := by
    rw [thermalFactor,pow_two,pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add,
      ← Real.exp_add,Real.exp_eq_one_iff]
    change -(4*(d:ℝ)/q)*t + (2*t+2*t) + (2*t/q+2*t/q) = 0
    field_simp
    unfold q order
    ring
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (thermalFactor_pos d t).le (sq_nonneg _))).trans h₃.le

theorem uniform_budget (hd : 2 ≤ d) (ht : uniformTime ≤ t) (hδ : 0 ≤ δ) :
    sourceBudget d δ t ≤ 1 := by
  have ht₀ := uniformTime_pos.trans_le ht
  have hq := order_pos hd
  have hR := thermalFactor_pos d t
  have hs : 9/10 ≤ scale t := by
    have he : Real.exp (-2*t) ≤ Real.exp (-Real.log 10) :=
      Real.exp_le_exp.mpr (by unfold uniformTime at ht; linarith)
    rw [Real.exp_neg (Real.log 10),Real.exp_log (by norm_num : (0:ℝ) < 10)] at he
    unfold scale
    linarith
  have hu := (scale_range ht₀).1
  have hi : 3*scale t/(scale t+δ*Real.exp (-2*t)) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hδ (Real.exp_pos (-2*t)).le]
  exact le_trans (mul_le_of_le_one_right (by positivity)
    (by nlinarith only [hi,hs] :
      3*scale t/(scale t+δ*Real.exp (-2*t))-5/2*scale t^2 ≤ 1))
    (uniform_factor hd ht)

#print axioms uniform_factor
#print axioms uniform_budget

end
end Landau.Sharp
