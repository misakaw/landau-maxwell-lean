module

public import Sharp.Hidden
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Landau.Sharp

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Numerical factor in the bridge-density sensitivity estimate. -/
theorem bridge_sensitivity_factor :
    (1.43 + 0.152 * Real.sqrt 3) * Real.sqrt 1.29 < 2 := by
  have h3 : Real.sqrt (3 : ℝ) < 1.733 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith
  have h129 : Real.sqrt (1.29 : ℝ) < 1.136 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.29)
    nlinarith
  have hfirst : 0 ≤ 1.43 + 0.152 * Real.sqrt 3 := by positivity
  have hfirst' : 1.43 + 0.152 * Real.sqrt 3 < 1.694 := by nlinarith
  have hprod : (1.43 + 0.152 * Real.sqrt 3) * Real.sqrt 1.29 <
      1.694 * 1.136 := by
    calc
      (1.43 + 0.152 * Real.sqrt 3) * Real.sqrt 1.29 <
          1.694 * Real.sqrt 1.29 := mul_lt_mul_of_pos_right hfirst' (by positivity)
      _ < 1.694 * 1.136 := mul_lt_mul_of_pos_left h129 (by norm_num)
  norm_num at hprod ⊢
  linarith

/-- The bridge predictor estimate uses (1+√2)tL² and t/s ≤ .53, k ≥ 1. -/
theorem bridge_clock_factor :
    (1 + Real.sqrt 2) * 0.53 < 1.29 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : Real.sqrt (2 : ℝ) < 1.415 := by nlinarith
  nlinarith

/-- The maximum of the mixed Gaussian parameter-score bound on λ ≤ 1/5. -/
theorem mixed_score_bound {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 5) :
    (1.2 + 1.5 * lam) / 0.99 + (5 / 2 : ℝ) * (1 + lam / 0.99) ^ 2 <
      (2.3 : ℝ) ^ 2 := by
  have hlin0 : 1.2 + 1.5 * lam ≤ 1.2 + 1.5 * (1 / 5 : ℝ) := by nlinarith
  have hlin : (1.2 + 1.5 * lam) / 0.99 ≤
      (1.2 + 1.5 * (1 / 5 : ℝ)) / 0.99 :=
    (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 0.99)).2 hlin0
  have hx : 0 ≤ 1 + lam / 0.99 := by positivity
  have hy0 : lam / 0.99 ≤ (1 / 5 : ℝ) / 0.99 :=
    (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 0.99)).2 hlam
  have hy : 1 + lam / 0.99 ≤ 1 + (1 / 5 : ℝ) / 0.99 := by linarith
  have hsq : (1 + lam / 0.99) ^ 2 ≤ (1 + (1 / 5 : ℝ) / 0.99) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (by positivity :
      0 ≤ (1 + (1 / 5 : ℝ) / 0.99) + (1 + lam / 0.99))]
  have hval : (1.2 + 1.5 * (1 / 5 : ℝ)) / 0.99 +
      (5 / 2 : ℝ) * (1 + (1 / 5 : ℝ) / 0.99) ^ 2 < (2.3 : ℝ) ^ 2 := by norm_num
  nlinarith

/-- The parameter-score multiplier constant used after the mixed identity. -/
theorem mixed_multiplier_constant :
    1.03 * Real.sqrt (3 / 0.98 : ℝ) < 1.81 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 0.98)
  have hnonneg : 0 ≤ Real.sqrt (3 / 0.98 : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- The direct derivative contribution has coefficient below 0.68. -/
theorem mixed_direct_constant :
    1.03 * Real.sqrt (1.60 / (4 * 0.95 * 0.98) : ℝ) < 0.68 := by
  have hs := Real.sq_sqrt (by norm_num :
    (0 : ℝ) ≤ 1.60 / (4 * 0.95 * 0.98))
  have hnonneg : 0 ≤ Real.sqrt (1.60 / (4 * 0.95 * 0.98) : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- Restoration score variance is strictly below δ² throughout q ≥ 5. -/
theorem restoration_score_factor :
    (6 / 5 : ℝ) / (2 * (0.98 : ℝ) ^ 2) < 1 := by norm_num

/-- The zero-time bridge and positive-time terms fit inside the stated envelope.
This packages the numerical stitching after the analytic estimates are proved. -/
theorem endmix_stitch {s q lam : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (hq : 5 ≤ q) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 1 / 5) :
    2 * (1 + 0.60 * s) * Real.sqrt (s / q) * lam +
        5 * s * Real.sqrt lam + 1.81 * s * lam * Real.sqrt lam ≤
      2 * Real.sqrt (s / q) * lam + s * (6 * Real.sqrt lam + 10 * lam) := by
  have hsq : 0 ≤ Real.sqrt (s / q) := Real.sqrt_nonneg _
  have hl : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
  have hratio : s / q ≤ 1 / 100 := by
    have hqpos : 0 < q := by linarith
    rw [div_le_iff₀ hqpos]
    nlinarith
  have hroot : Real.sqrt (s / q) ≤ 1 / 10 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ s / q by positivity)
    nlinarith
  have hsmall : 1.2 * Real.sqrt (s / q) * lam ≤ 0.12 * lam := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 1.2)) hlam0
    norm_num at hh ⊢
    linarith
  have hsmall' : 1.81 * lam * Real.sqrt lam ≤ 1.81 * lam := by
    have hsqrtLam : Real.sqrt lam ≤ 1 := by
      have h := Real.sq_sqrt hlam0
      nlinarith
    have hh := mul_le_mul_of_nonneg_left hsqrtLam (by positivity : (0:ℝ) ≤ 1.81 * lam)
    nlinarith
  have hsmallS := mul_le_mul_of_nonneg_left hsmall hs0
  have hsmallS' := mul_le_mul_of_nonneg_left hsmall' hs0
  nlinarith [mul_nonneg hs0 hl]

#print axioms bridge_sensitivity_factor
#print axioms bridge_clock_factor
#print axioms mixed_score_bound
#print axioms mixed_multiplier_constant
#print axioms mixed_direct_constant
#print axioms restoration_score_factor
#print axioms endmix_stitch

end Landau.Sharp
