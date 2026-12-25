module
public import Sharp.IntegratedScale
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {t : ℝ}

/-- Dropping the dimension-dependent part of the exponential only here. -/
theorem thermal_square (hd : 2 ≤ d) (ht : 0 ≤ t) :
    thermalFactor d t * (Real.exp (2*t))^2 ≤ 1 := by
  have hq := order_pos hd
  have he : 4 ≤ relaxationRate d := by
    rw [relaxationRate,le_div_iff₀ hq,order]
    linarith
  rw [thermalFactor,pow_two,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_right he ht]

/-- Completing a square gives a single comparison with no initial
Fisher information bound. K is allowed to be zero. -/
theorem quadratic_source {d r K A E Y P : ℝ}
    (hd : 0 < d) (he : 0 ≤ E) (ha : 0 ≤ A)
    (hk : A*((1+E)^2-r) ≤ K) (hr : r + K/4 ≤ 1) (hk₀ : 0 ≤ K)
    (hp : P/2 + Y + Y^2/d ≤ A*(Y+d)) :
    2*E*Y + E^2*(Y+P/2) ≤ d + d*K := by
  have he₂ : A*E^2 ≤ K := by
    apply le_trans _ hk
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hr,hk₀,he]) ha
  have hi : A*E*(1+E)+(A*E)^2/4 ≤ K := by
    linarith only [hk, mul_le_mul_of_nonneg_left he₂ ha,
      mul_le_mul_of_nonneg_left hr ha, mul_nonneg ha he]
  have hs : 0 ≤ (E*Y - d - d*A*E/2)^2 := sq_nonneg _
  have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg E)
  field_simp at hh
  apply le_of_mul_le_mul_left _ hd
  linarith only [hs,hh,mul_le_mul_of_nonneg_left hi (sq_nonneg d)]

/-- Uniform scalar comparison for the Maxwell relaxation factor. -/
theorem thermal_source (hd : 2 ≤ d) (ht : 0 ≤ t) {r K Y P : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hk : r+K/4 ≤ 1) (hk₀ : 0 ≤ K)
    (hp : P/2 + Y + Y^2/(d:ℝ) ≤
      K*thermalFactor d t/(1-r*thermalFactor d t)*(Y+d)) :
    2*(Real.exp (2*t)-1)*Y + (Real.exp (2*t)-1)^2*(Y+P/2) ≤
      (d:ℝ)+(d:ℝ)*K := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : 0 ≤ Real.exp (2*t)-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))
  have ha : 0 < 1-r*thermalFactor d t := by
    linarith only [hr',mul_le_mul_of_nonneg_left (thermalFactor_le hd ht) hr]
  have hp' := thermalFactor_pos d t
  refine quadratic_source hd' he (by positivity) ?_ hk hk₀ hp
  rw [div_mul_eq_mul_div,div_le_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left (thermal_square hd ht) hk₀]

#print axioms thermal_square
#print axioms quadratic_source
#print axioms thermal_source
end
end Landau.Sharp
