module
public import Sharp.PhysicalLate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {ν : Curve d} {t a b : ℝ}




private theorem small_time_test {d E A Y P : ℝ} (hd : 2 ≤ d) (he : 0 ≤ E)
    (ha : 0 ≤ A) (hk : d*(A*E*(1+E)) ≤ 7/8)
    (hp : P/2 + Y + Y^2/d ≤ A*(Y+d)) :
    2*E*Y + E^2*(Y+P/2) ≤ d + 1 := by
  have hd₀ : 0 < d := by linarith
  have ht : d*(A*E) ≤ 7/8 := by
    linarith only [hk,mul_nonneg (mul_nonneg hd₀.le ha) (sq_nonneg E)]
  have hm : A*E ≤ 1/2 := by
    linarith only [ht,mul_le_mul_of_nonneg_right hd (mul_nonneg ha he)]
  have hi : d*(A*E*(1+E)) + d*(A*E)^2/4 ≤ 1 := by
    linarith only [hk,mul_le_mul ht hm (mul_nonneg ha he) (by norm_num : (0:ℝ) ≤ 7/8)]
  have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg E)
  field_simp at hh
  apply le_of_mul_le_mul_left _ hd₀
  linarith only [sq_nonneg (E*Y - d - d*A*E/2),hh,mul_le_mul_of_nonneg_left hi hd₀.le]

theorem early_scalar (hd : 2 ≤ d) (ht : 0 ≤ t) {r Y P : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 8*(d:ℝ)*(Real.exp (2*t)-1) ≤ 1-r)
    (hp : P/2 + Y + Y^2/(d:ℝ) ≤
      7*thermalFactor d t/(1-r*thermalFactor d t)*(Y+d)) :
    2*(Real.exp (2*t)-1)*Y + (Real.exp (2*t)-1)^2*(Y+P/2) ≤ (d:ℝ)+1 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have he : 0 ≤ Real.exp (2*t)-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))
  have hR := thermalFactor_pos d t
  have ha : 0 < 1-r*thermalFactor d t := by
    linarith only [hr',mul_le_mul_of_nonneg_left (thermalFactor_le hd ht) hr]
  refine small_time_test hd' he (by positivity) ?_ hp
  have hx : thermalFactor d t*Real.exp (2*t) ≤ 1 := by
    apply le_trans _ (thermal_square hd ht)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [he]) hR.le
  rw [add_sub_cancel,div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_div_iff₀ ha (by norm_num)]
  linarith only [hs,mul_le_mul_of_nonneg_left hx
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) he),mul_le_mul_of_nonneg_left
      (thermalFactor_le hd ht) hr]

#print axioms early_scalar
end
end Landau.Sharp
