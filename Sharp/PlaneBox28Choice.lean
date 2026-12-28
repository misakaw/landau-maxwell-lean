module
public import Sharp.PlaneBox28GridA
public import Sharp.PlaneBox28GridB
public import Sharp.PlaneBox28GridC
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBox

open PlaneMix PlaneAxis

variable {x y z p q w : ℝ}


theorem middle_pass (hx : 0 ≤ x) (hu : x ≤ 9/25) (hy : y^2 ≤ 1)
    (hc : y^2 ≤ 25/36 ∨ 3/10 ≤ x) :
    0 ≤ margin (1-x) y (slope x) := by
  apply nonneg_of_mul_nonneg_right (a:=(3600:ℝ)) _ (by norm_num)
  rw [middlePower_identity]
  rcases hc with h|h
  · have hk := boxA (x:=25/9*x) (y:=36/25*y^2) (by positivity) (by linarith)
      (by positivity) (by linarith)
    convert hk using 2 <;> ring
  have h₀ : 0 ≤ 50/3*(x-3/10) := by linarith
  have h₁ : 50/3*(x-3/10) ≤ 1 := by linarith
  rcases le_total (y^2) (4/5) with h'|h'
  · have hk := boxB (y:=5/4*y^2) h₀ h₁ (by positivity) (by linarith)
    convert hk using 2 <;> ring
  have hk := boxC (y:=5*(y^2-4/5)) h₀ h₁ (by linarith) (by linarith)
  convert hk using 2 <;> ring

#print axioms middle_pass

end PlaneBox

end
end Landau.Sharp
