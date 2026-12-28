module
public import Sharp.TiltMixed28Square
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


variable {x y A B C D U V : ℝ}

def rate (x : ℝ) := 17/8+25/12*x

def primitive (x : ℝ) := 17/8*x+25/24*x^2

theorem primitive_nonneg (hx : 0 ≤ x) : 0 ≤ primitive x := by
  unfold primitive
  positivity

theorem primitive_le (hx : x ∈ Icc (0:ℝ) (3/25)) : primitive x ≤ 9/4*x := by
  unfold primitive
  linarith only [mul_le_mul_of_nonneg_right hx.2 hx.1]

theorem primitive_diff (x : ℝ) : HasDerivAt primitive (rate x) x := by
  unfold primitive rate
  convert ((hasDerivAt_id' x).const_mul (17/8)).add
    (((hasDerivAt_id' x).pow 2).const_mul (25/24)) using 1
  ring

theorem upper_square {z z₀ : ℝ} (hz : 0 ≤ z₀) (h : z^2 ≤ z₀^2) : z ≤ z₀ :=
  (le_abs_self _).trans (by simpa only [abs_of_nonneg hz] using (sq_le_sq.mp h))

/-- The four summands are two projected velocity terms and two
posterior fluctuations paired with the same parameter score.
The affine allowance averages to at most 9/4 over the time range. -/
theorem budget (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : A^2 ≤ 28/100*y*(52/100))
    (hb : B^2 ≤ 501/1000*y*(51/100))
    (hc : C^2 ≤ 152/100*y)
    (hd : D^2 ≤ 152/100*((5/3*x)^2*y)) :
    A+B+C+D ≤ rate x*Real.sqrt y := by
  have ha' : A ≤ 191/500*Real.sqrt y := by
    apply upper_square (by positivity)
    rw [mul_pow,Real.sq_sqrt hy]
    linarith only [ha,hy]
  have hb' : B ≤ 253/500*Real.sqrt y := by
    apply upper_square (by positivity)
    rw [mul_pow,Real.sq_sqrt hy]
    linarith only [hb,hy]
  have hc' : C ≤ 37/30*Real.sqrt y := by
    apply upper_square (by positivity)
    rw [mul_pow,Real.sq_sqrt hy]
    linarith only [hc,hy]
  have hd' : D ≤ 37/30*(5/3*x)*Real.sqrt y := by
    apply upper_square (by positivity)
    rw [mul_pow,Real.sq_sqrt hy]
    linarith only [hd,mul_nonneg (sq_nonneg x) hy]
  unfold rate
  linarith only [ha',hb',hc',hd',Real.sqrt_nonneg y,
    mul_nonneg hx (Real.sqrt_nonneg y)]

theorem pair_bound {g S : Ω → ℝ} (hg : MemLp g 2 ρ) (hS : MemLp S 2 ρ)
    (hu : (∫ w, (g w)^2 ∂ρ) ≤ U) (hv : (∫ w, (S w)^2 ∂ρ) ≤ V) :
    (∫ w, g w * S w ∂ρ)^2 ≤ U*V := by
  exact (pair_square hg hS).trans (mul_le_mul hu hv (integral_nonneg fun w => sq_nonneg _)
    ((integral_nonneg fun w => sq_nonneg _).trans hu))

#print axioms budget
#print axioms pair_bound

end TiltMixed

end
end Landau.Sharp
