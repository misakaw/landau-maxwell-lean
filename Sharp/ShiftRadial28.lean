module
public import Sharp.TangentStrictOrder28
public import Sharp.MovingRegular28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


open ProbabilityTheory
open scoped NNReal

variable {j : Fin d} {x y : Space d} {c u v : ℝ}

/-- Radial order of the tangent entropy survives exactly at the
degenerate boundary. The two axial coordinates must agree. -/
theorem tangent_radial [NeZero d] (hd : 2 ≤ d) (hc : 0 ≤ c)
    (hxy : x j = y j) (hle : r2 x ≤ r2 y) :
    Moving.H (Moving.tangent j c y) ≤ Moving.H (Moving.tangent j c x) := by
  cases d with
  | zero => omega
  | succ q =>
    have hq : 0 < q := by omega
    have hz : r2 (Tangent.side j x) ≤ r2 (Tangent.side j y) := by
      rw [Tangent.side_r2 j x,Tangent.side_r2 j y,hxy] at hle
      linarith
    have hr : r2 (Tangent.offset j x) ≤ r2 (Tangent.offset j y) := by
      simp only [r2,Tangent.offset,div_pow,← Finset.sum_div,hxy]
      exact div_le_div_of_nonneg_right hz (sq_nonneg _)
    obtain ⟨E,he,_,_⟩ := universal_realization hd
    have hp := brownianPsi_radial (Tangent.traceB_standard E he hq 0 0)
      (Tangent.traceB_indep E he 0 0) (Tangent.floorVar_pos hq hc).ne' hr
    have hx := Tangent.exact_entropy E he hq hc j x
    rw [hxy] at hx
    linarith only [hp,hx,Tangent.exact_entropy E he hq hc j y]

def line (j : Fin d) (a : ℝ) (w : Space d) (r : ℝ) : Space d := a • e j + r • w

theorem line_start (j : Fin d) (w : Space d) (hw : w j = 0) (a t z : ℝ) :
    Moving.start j t (line j a w z) = a • e j + (Real.sqrt t*z) • w := by
  ext k
  by_cases hk : k=j
  · subst k
    simp [Moving.start,line,hw]
  simp [Moving.start,line,e,hk,(Ne.symm hk),mul_assoc]

theorem line_mono {w : Space d} (hw : w j = 0) (a : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) :
    r2 (line j a w u) ≤ r2 (line j a w v) := by
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k=j
  · subst k
    simp [line,hw]
  simp only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,ite_eq_right (Ne.symm hk),mul_zero,
    zero_add,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hv 2) (sq_nonneg _)

theorem line_order [NeZero d] (hd : 2 ≤ d) (hc : 0 ≤ c)
    {w : Space d} (hw : w j = 0) (a : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) :
    Moving.H (Moving.tangent j c (line j a w v)) ≤
      Moving.H (Moving.tangent j c (line j a w u)) :=
  tangent_radial hd hc (by simp [line,hw]) (line_mono hw a hu hv)

#print axioms line_order

end Shift

end
end Landau.Sharp
