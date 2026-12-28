module
public import Sharp.PlaneMix28Base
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


/-- Homogeneous Bernstein expansion with binomial factors absorbed
into the natural coefficients. Zero coefficients are permitted. -/
def series (x : ℝ) : List ℕ → ℝ
  | [] => 0
  | c::cs => c*(1-x)^cs.length + x*series x cs

def grid (x y : ℝ) : List (List ℕ) → ℝ
  | [] => 0
  | c::cs => series x c*(1-y)^cs.length + y*grid x y cs

theorem series_nonneg (hx : 0 ≤ x) (hu : x ≤ 1) (c : List ℕ) :
    0 ≤ series x c := by
  induction c with
  | nil => exact le_rfl
  | cons a c ih =>
    rw [series]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg a)
      (pow_nonneg (sub_nonneg.mpr hu) _)) (mul_nonneg hx ih)

theorem grid_nonneg (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y) (hv : y ≤ 1)
    (c : List (List ℕ)) : 0 ≤ grid x y c := by
  induction c with
  | nil => exact le_rfl
  | cons a c ih =>
    rw [grid]
    exact add_nonneg (mul_nonneg (series_nonneg hx hu a)
      (pow_nonneg (sub_nonneg.mpr hv) _)) (mul_nonneg hy ih)

def capP (x : ℝ) := x^2*(31/20-x)
def capQ (x : ℝ) := x*(11/2-(27/4)*x)

#print axioms grid_nonneg

end PlaneBox

end
end Landau.Sharp
