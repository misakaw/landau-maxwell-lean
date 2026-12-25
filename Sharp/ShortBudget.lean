module
public import Sharp.AxisBudget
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

def onset (d : ℕ) (t : ℝ) :=
  (3*((d:ℝ)/order d)^2-1)*(Real.exp (2*t)-1)

theorem onset_factor (hd : 2 ≤ d) :
    0 < 3*((d:ℝ)/order d)^2-1 := by
  have hq := order_pos hd
  have hh : 1 ≤ (d:ℝ)/order d := by
    rw [le_div_iff₀ hq,order]
    linarith
  nlinarith

theorem onset_pos (hd : 2 ≤ d) (ht : 0 < t) : 0 < onset d t :=
  mul_pos (onset_factor hd) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))

theorem onset_mono (hd : 2 ≤ d) : Monotone (onset d) := by
  exact fun _ _ ht => mul_le_mul_of_nonneg_left (sub_le_sub_right
    (Real.exp_le_exp.mpr (by linarith)) _) (onset_factor hd).le

theorem short_budget (hd : 2 ≤ d) (ht : 0 < t) (hδ : onset d t ≤ δ) :
    sourceBudget d δ t ≤ 1 := by
  have hp := (onset_pos hd ht).trans_le hδ
  have hq := order_pos hd
  have hR := thermalFactor_pos d t
  have hs := (scale_range ht).1
  have hv : (Real.exp (2*t)-1)*Real.exp (-2*t) = scale t := by
    rw [sub_mul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul,scale,neg_mul]
  have hl := mul_le_mul_of_nonneg_right hδ (Real.exp_pos (-2*t)).le
  rw [onset,mul_assoc,hv] at hl
  unfold sourceBudget
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (thermal_square hd ht.le)) (by positivity)) ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hl]

#print axioms short_budget

end
end Landau.Sharp
