module
public import Sharp.TangentRiemann28
public import Sharp.TangentFunctional28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


def pathVar (m : ℝ≥0) (z : Space q) (Y : Traces (Fin q)) :=
  (m:ℝ) + ∫ t in (0:ℝ)..1, r2 (z + Real.sqrt 2 • point Y t)

theorem point_cont {Y : Traces (Fin q)} (hY : ∀ i, Continuous (Y i)) :
    Continuous (point Y) :=
  continuous_pi fun i => (hY i).comp continuous_real_toNNReal

theorem integrated_bath (hq : 0 < q) (hc : 0 ≤ c) :
    (∫ t in (0:ℝ)..1, (q:ℝ)*c/base q + 4*q*t) = (floorVar q c : ℝ) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun t : ℝ => 4*(q:ℝ)*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,
    floorVar_val hq hc,smul_eq_mul]
  ring

theorem variance_limit (hq : 0 < q) (hc : 0 ≤ c) (z : Space q) {Y : Traces (Fin q)}
    (hY : ∀ i, Continuous (Y i)) :
    Tendsto (fun n => V c z n Y) atTop (𝓝 (pathVar (floorVar q c) z Y)) := by
  have hr : Continuous (fun t => r2 (z + Real.sqrt 2 • point Y t)) := by
    have := point_cont hY
    unfold r2
    fun_prop
  have hb : Continuous (fun t : ℝ => (q:ℝ)*c/base q + 4*q*t) := by fun_prop
  have h := rect_limit (f := fun t : ℝ => (q:ℝ)*c/base q + 4*q*t +
    r2 (z + Real.sqrt 2 • point Y t)) (hb.add hr)
  rw [intervalIntegral.integral_add (hb.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    integrated_bath hq hc] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [V,variance,coeffs,beta_sq hq hc (tick_nonneg _ _),rect]

end Tangent

end
end Landau.Sharp
