module
public import Sharp.PlaneBox28Bern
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


/-- Algebraic variables are x = 1-exp(-2t), p = 1-x, y = 1-δ.
The sign of y identifies the coordinate. -/
def width (p : ℝ) := 1-p^2
def band (p : ℝ) := p*(1+p+p^2)/3
def det (p y : ℝ) := 1-y^2*(band p)^2
def factor (p y : ℝ) := 1-y*p^2
def room (p y : ℝ) :=
  p*(3-p)*(1-y^2*p^4) - 4*y^2*p^4*width p

def fisherN (p y : ℝ) :=
  p - y*p^2*width p + y^2*((band p)^2 - p^5*(1+p))

def resN (p y : ℝ) :=
  ((capP (1-p)+capQ (1-p)+y*(capP (1-p)-capQ (1-p)))/2) *
    factor p y * (1+p^2) + 4*(1-y^2)*p^4

def term (p y w : ℝ) :=
  fisherN p y * resN p y * (1+y*p^2)^2 * (1+y*w)

/-- Cleared numerator for the weighted Cauchy inequality. The two
weights are (1 - y*w)/2 and (1 + y*w)/2. -/
def margin (p y w : ℝ) :=
  room p y ^ 2 * det p y * (1+p^2) * (1-y^2*w^2) -
    2 * width p * (term p y w + term p (-y) w)

def slope (x : ℝ) := -7/10 + (13/4)*x
def axialSlope (x : ℝ) := 9/20 - x/4

theorem positive_width (hp : 0 < p) (hu : p < 1) : 0 < width p :=
  sub_pos.mpr (pow_lt_one₀ hp.le hu (by decide))

theorem positive_factor (hp : 0 < p) (hu : p < 1) (hy : y ≤ 1) :
    0 < factor p y := by
  unfold factor
  linarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg p),
    pow_lt_one₀ hp.le hu (show (2:ℕ) ≠ 0 by decide)]

theorem positive_det (hp : 0 < p) (hu : p < 1) (hy : y^2 ≤ 1) :
    0 < det p y := by
  have hb : 0 < band p := by unfold band;positivity
  have hb' : band p < 1 := by
    unfold band
    linarith only [hu,pow_le_one₀ hp.le hu.le (n:=2),pow_le_one₀ hp.le hu.le (n:=3)]
  exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left (sq_nonneg _) hy)
    (pow_lt_one₀ hb.le hb' (by decide)))

theorem positive_room (hp : 0 < p) (hu : p < 1) (hy : y^2 ≤ 1) :
    0 < room p y := by
  have hx := sub_pos.mpr hu
  have hw := positive_width hp hu
  have h₀ : 0 < 3-p := by linarith
  have he : room p y = width p*p*(1-p)*(3+2*p+5*p^2) +
      (1-y^2)*p^4*(p*(3-p)+4*width p) := by
    unfold room width
    ring
  rw [he]
  have ha := sub_nonneg.mpr hy
  positivity

#print axioms positive_room

end PlaneBox

end
end Landau.Sharp
