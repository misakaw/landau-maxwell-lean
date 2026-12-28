module
public import Sharp.PlaneBudget28MarginJoin
public import Sharp.PlaneBudget28Box
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

/-- Both proposed supersolutions are positive throughout the interval
used for the price comparison. -/
theorem physical_envelopes {x y : ℝ} (hx : 0 < x) (hxu : x ≤ 3/25)
    (hy : 1/2 ≤ y) (hyu : y ≤ 11/20) :
    0 < linPactual x y ∧ 0 < linQactual x y := by
  have hy0 : 0 ≤ y := by linarith
  have hH : 0 < remH x y := by unfold remH; positivity
  have ht : 0 < remTime x y := by unfold remTime; positivity
  have ht' : remTime x y ≤ 13/100 := by
    have hs := mul_le_mul hyu (pow_le_pow_left₀ hx.le hxu 2)
      (sq_nonneg _) (by norm_num)
    unfold remTime
    linarith
  have hk := mul_le_mul_of_nonneg_right ht' (sq_nonneg (remTime x y))
  have hP : 0 < 31/5 - 22*remTime x y+46*(remTime x y)^2-49*(remTime x y)^3 := by
    linarith only [ht',hk,sq_nonneg (remTime x y)]
  have hQ : 0 < 11-40*remTime x y+77*(remTime x y)^2-87*(remTime x y)^3 := by
    linarith only [ht',hk,sq_nonneg (remTime x y)]
  obtain ⟨hp,hq⟩ := linear_scale_envelopes x y hH.ne'
  rw [hp,hq]
  exact ⟨mul_pos (by positivity) hP,mul_pos (by positivity) hQ⟩

/-- A purely scalar inequality with the physical time substituted.
Comparing the actual two residuals with these envelopes is a separate step. -/
theorem physical_price_budget (ht : 0 < t) (hx : chi t ≤ 3/25) :
    linS (chi t)*Real.sqrt (linHotExcess (chi t)*linPactual (chi t) ((t-chi t)/(chi t)^2)) +
    linS (chi t)*Real.sqrt (linColdExcess (chi t)*linQactual (chi t) ((t-chi t)/(chi t)^2))
      ≤ linGap (chi t) := by
  have hx0 : 0 < chi t := by
    rw [chi,sub_pos,Real.exp_lt_one_iff]
    linarith
  have hS : 0 ≤ linS (chi t) := by
    rw [linS,linU]
    nlinarith
  obtain ⟨hl,hu⟩ := physical_remainder_box ht rfl hx
  obtain ⟨hP,hQ⟩ := physical_envelopes hx0 hx hl hu
  obtain ⟨hbm,hbp,hC,hE⟩ := rank_one_positive_denominators hx0 (by linarith)
  obtain ⟨hg,hp,hq⟩ := rank_one_scalar_positive hx0 hx
  exact lin_price_sqrt_budget _ _ hS hg.le (mul_pos hp hP).le (mul_pos hq hQ).le
    (linInfoMargin_nonneg_of_box hx0.le hx hl hu) hbm hbp hC hE

#print axioms physical_price_budget

end PlaneAxis

end
end Landau.Sharp
