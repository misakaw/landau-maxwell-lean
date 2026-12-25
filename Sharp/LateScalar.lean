module
public import Sharp.HotDirection
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {ν : Curve d} {t r l K : ℝ}



/-- Dimension-dependent finite cutoff for a continuation argument. -/
def lastTime (d : ℕ) := order d / 4 * Real.log (7*(d:ℝ)+1)

theorem lastTime_pos (hd : 2 ≤ d) : 0 < lastTime d := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact mul_pos (div_pos (order_pos hd) (by norm_num)) (Real.log_pos (by linarith))

theorem late_thermal (hd : 2 ≤ d) (ht : lastTime d ≤ t) :
    thermalFactor d t * (Real.exp (2*t))^2 * (7*(d:ℝ)+1) ≤ 1 := by
  have hq := order_pos hd
  have he : 0 < 7*(d:ℝ)+1 := by positivity
  rw [thermalFactor,pow_two,← Real.exp_add,← Real.exp_add,
    ← Real.exp_log he,← Real.exp_add,Real.exp_le_one_iff]
  unfold lastTime at ht
  unfold relaxationRate
  apply le_of_mul_le_mul_left _ hq
  field_simp
  have hq' : order d = (d:ℝ)-1 := rfl
  rw [mul_comm (7:ℝ) (d:ℝ)] at ht
  have h := congrArg (fun q => q*t) hq'
  linarith only [ht,h]

theorem late_scalar (hd : 2 ≤ d) (ht : lastTime d ≤ t) {Y P : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (hp : P/2 + Y + Y^2/(d:ℝ) ≤
      7*thermalFactor d t/(1-r*thermalFactor d t)*(Y+d)) :
    2*(Real.exp (2*t)-1)*Y + (Real.exp (2*t)-1)^2*(Y+P/2) ≤ (d:ℝ)+1 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by linarith
  have ht₀ := (lastTime_pos hd).trans_le ht
  have he : 1 ≤ Real.exp (2*t) := Real.one_le_exp_iff.mpr (by linarith)
  have hR := thermalFactor_pos d t
  have ha : 0 < 1-r*thermalFactor d t := by
    linarith only [hr',mul_le_mul_of_nonneg_left (thermalFactor_le hd ht₀.le) hr]
  have hK : 0 + (1/(d:ℝ))/4 ≤ 1 := by field_simp; linarith
  have hcoeff : 7*thermalFactor d t/(1-r*thermalFactor d t) *
      ((1+(Real.exp (2*t)-1))^2-0) ≤ 1/(d:ℝ) := by
    rw [add_sub_cancel,sub_zero,div_mul_eq_mul_div,div_le_div_iff₀ ha hd₀]
    have hw : r ≤ Real.exp (2*t)^2 := by nlinarith
    linarith only [late_thermal hd ht,mul_le_mul_of_nonneg_right hw hR.le]
  have hk := quadratic_source hd₀ (sub_nonneg.mpr he) (by positivity) hcoeff hK
    (by positivity) hp
  rwa [mul_one_div,div_self hd₀.ne'] at hk

#print axioms late_thermal
#print axioms late_scalar
end
end Landau.Sharp
