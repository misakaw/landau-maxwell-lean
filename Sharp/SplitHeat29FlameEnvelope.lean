module
public import Sharp.SplitHeat29FlameTray
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
variable {y w z a b c P : ℝ}

/-- A scalar estimate for three comparison errors with different scalings. -/
def envelope (y w : ℝ) :=
  11/6*y*Real.sqrt w+3/5*Real.sqrt y*w+5/2*y*w*Real.sqrt w

theorem quintic (hz : 0 ≤ z) :
    (1-8*z^2)*(11/6*z+6/5*z^2+5/2*z^3-1/4) ≤ 13/4*z^2 := by
  have h : 0 ≤ (z-1/5)^2*(2563/1500+2761/150*z+88/5*z^2+20*z^3) := by
    positivity
  linarith only [h,sq_nonneg (z-1/5+427/37500)]

theorem envelope_bound (hy : 0 ≤ y) (hw : 0 ≤ w) (hh : 8*w+10*y ≤ 1) :
    envelope y w ≤ y/4+2*w/5 := by
  let x := Real.sqrt y
  let u := Real.sqrt w
  have hx : x^2 = y := Real.sq_sqrt hy
  have hu : u^2 = w := Real.sq_sqrt hw
  have ho : x ≤ 2*y+1/8 := by linarith only [hx,sq_nonneg (x-1/4)]
  have hf : y*(11/6*u+6/5*u^2+5/2*u^3-1/4) ≤ 13/40*u^2 := by
    rcases le_total (11/6*u+6/5*u^2+5/2*u^3-1/4) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hy h).trans (by positivity)
    have hn : 10*y ≤ 1-8*u^2 := by linarith only [hh,hu]
    have hq := quintic (show 0 ≤ u from Real.sqrt_nonneg w)
    linarith only [mul_le_mul_of_nonneg_right hn h,hq]
  change 11/6*y*u+3/5*x*w+5/2*y*w*u ≤ y/4+2*w/5
  rw [← hu]
  linarith only [hf,mul_le_mul_of_nonneg_right ho (sq_nonneg u)]

theorem envelope_parts (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hh : P ≤ a+b+c) (ha : 36*a^2 ≤ 121*y^2*w)
    (hb : 25*b^2 ≤ 9*y*w^2) (hc : 4*c^2 ≤ 25*y^2*w^3) :
    P ≤ envelope y w := by
  have A : a ≤ 11/6*y*Real.sqrt w := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hw]
    linarith only [ha]
  have B : b ≤ 3/5*Real.sqrt y*w := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hy]
    linarith only [hb]
  have C : c ≤ 5/2*y*w*Real.sqrt w := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hw]
    linarith only [hc]
  exact hh.trans (add_le_add (add_le_add A B) C)

#print axioms quintic
#print axioms envelope_bound
#print axioms envelope_parts

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
