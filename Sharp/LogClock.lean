module
public import Sharp.CenteredRate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

theorem thermal_budget (hd : 2 ≤ d) (ht : 0 ≤ t) :
    ((d:ℝ)/order d)^2 * thermalFactor d t * (Real.exp (2*t)-1)^2 ≤ 1 := by
  let q := order d
  have hq : 0 < q := order_pos hd
  have hn : (d:ℝ)/q = 1+1/q := by field_simp; unfold q order; ring
  have hs : 0 ≤ 1-Real.exp (-(2*t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h₁ : (d:ℝ)/q * (1-Real.exp (-(2*t))) ≤ Real.exp (2*t/q) := by
    rw [hn,add_mul,one_mul,one_div,inv_mul_eq_div]
    have hu : 1-Real.exp (-(2*t)) ≤ 2*t := by linarith only [Real.add_one_le_exp (-(2*t))]
    linarith only [Real.exp_pos (-(2*t)),div_le_div_of_nonneg_right hu hq.le,
      Real.add_one_le_exp (2*t/q)]
  have h₂ := pow_le_pow_left₀ (show 0 ≤ (d:ℝ)/q * (1-Real.exp (-(2*t))) by positivity) h₁ 2
  have h₃ : thermalFactor d t * Real.exp (2*t)^2 * Real.exp (2*t/q)^2 = 1 := by
    rw [thermalFactor,pow_two,pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add,
      ← Real.exp_add,Real.exp_eq_one_iff]
    change -(4*(d:ℝ)/q)*t + (2*t+2*t) + (2*t/q+2*t/q) = 0
    field_simp
    unfold q order
    ring
  have he : Real.exp (2*t)-1 = Real.exp (2*t)*(1-Real.exp (-(2*t))) := by
    rw [mul_sub,mul_one,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [he,mul_pow]
  refine le_trans ?_ h₃.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (thermalFactor_pos _ _).le (sq_nonneg _)))
  unfold q
  ring

def logTime (d : ℕ) := Real.log (16*(d:ℝ))/2

theorem logTime_pos (hd : 2 ≤ d) : 0 < logTime d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (Real.log_pos (by linarith)) (by norm_num)

theorem log_coefficient (hd : 2 ≤ d) (ht : logTime d ≤ t) :
    (d:ℝ)*(7*thermalFactor d t/(1-thermalFactor d t)*(Real.exp (2*t)-1)) ≤ 7/16 := by
  have ht₀ := (logTime_pos hd).trans_le ht
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have he : 16*(d:ℝ) ≤ Real.exp (2*t) :=
    (Real.log_le_iff_le_exp (by linarith : (0:ℝ) < 16*d)).mp (by unfold logTime at ht; linarith)
  have hs := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith : 0 ≤ 2*t))
  have hR := thermalFactor_pos d t
  have hr := sub_pos.mpr (thermal_strict hd ht₀)
  field_simp
  linarith only [thermal_square hd ht₀.le,
    mul_nonneg hR.le (mul_nonneg (sub_nonneg.mpr he) hs),mul_nonneg hR.le hs]

#print axioms thermal_budget
#print axioms log_coefficient

end
end Landau.Sharp
