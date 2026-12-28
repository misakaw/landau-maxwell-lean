module
public import Sharp.PlaneBudget28Linear

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false

namespace PlaneAxis

/-- The polynomial certificate has the orientation needed for a supersolution:
the time derivative plus the linear loss terms dominates the quadratic forcing. -/
theorem linP_supersolution_of_certificate (x y : ℝ)
    (hC : 0 < linC x) (hE : 0 < linE x)
    (hcert : 0 ≤ linFPnum x y) :
    linPprime x y + 4*linPbar x y - 2*linQbar x y ≥ linF x y := by
  have hden : 0 < (linC x)^2*linE x := mul_pos (sq_pos_of_pos hC) hE
  have hfp : 0 ≤ linFP x y := by
    have hmul : 0 ≤ (linC x)^2*linE x*linFP x y := by
      rw [linFP_clear x y hC.ne' hE.ne']
      exact hcert
    exact (mul_nonneg_iff_of_pos_left hden).mp hmul
  unfold linFP at hfp
  linarith

/-- Companion cold-axis comparison for the same corrected physical-time derivatives. -/
theorem linQ_supersolution_of_certificate (x y : ℝ)
    (hC : 0 < linC x) (hE : 0 < linE x)
    (hcert : 0 ≤ linGQnum x y) :
    linQprime x y + 4*linQbar x y - 2*linPbar x y ≥ linG x y := by
  have hR : 0 < 1+linR x := by
    unfold linR
    positivity
  have hden : 0 < 2*linC x*(linE x)^2*(1+linR x) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hC) (sq_pos_of_pos hE)) hR
  have hgq : 0 ≤ linGQ x y := by
    have hmul : 0 ≤ 2*linC x*(linE x)^2*(1+linR x)*linGQ x y := by
      rw [linGQ_clear x y hC.ne' hE.ne']
      exact hcert
    exact (mul_nonneg_iff_of_pos_left hden).mp hmul
  unfold linGQ at hgq
  linarith

/-- Strict certificate margins remain strict after clearing the positive
denominators in the actual linear-clock ODE. -/
theorem linP_strict_supersolution_of_certificate (x y : ℝ)
    (hC : 0 < linC x) (hE : 0 < linE x)
    (hcert : 0 < linFPnum x y) :
    linPprime x y + 4*linPbar x y - 2*linQbar x y > linF x y := by
  have hden : 0 < (linC x)^2*linE x := mul_pos (sq_pos_of_pos hC) hE
  have hfp : 0 < linFP x y := by
    have hmul : 0 < (linC x)^2*linE x*linFP x y := by
      rw [linFP_clear x y hC.ne' hE.ne']
      exact hcert
    exact (mul_pos_iff_of_pos_left hden).mp hmul
  unfold linFP at hfp
  linarith

end PlaneAxis
end
end Landau.Sharp
