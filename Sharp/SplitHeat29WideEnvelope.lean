module
public import Sharp.Pack29WideCert
public import Sharp.SplitHeat29FlameEnvelope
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

def wideEnvelope (y w : ℝ) :=
  16/7*y*Real.sqrt w+3/5*Real.sqrt y*w+5/2*y*w*Real.sqrt w

theorem sixth (hz : 0 ≤ z) :
    (1-8*z^2)*(16/7*z-1/10*z^2+5/2*z^3+7*z^4-27/100) ≤
      39/10*z^2-9/2*z^4 := by
  have h : 0 ≤ (z-1/5)^2*(4841/1750+26351/1750*z+121/50*z^2+212/5*z^3+56*z^4) := by
    positivity
  linarith only [h,sq_nonneg (z-1/5+9559/437500)]

theorem wideEnvelope_bound (hy : 0 ≤ y) (hw : 0 ≤ w) (hh : 8*w+10*y ≤ 1) :
    wideEnvelope y w ≤ wide y w := by
  let x := Real.sqrt y
  let u := Real.sqrt w
  have hx : x^2 = y := Real.sq_sqrt hy
  have hu : u^2 = w := Real.sq_sqrt hw
  have ho : x ≤ 2*y+1/8 := by linarith only [hx,sq_nonneg (x-1/4)]
  let F := 16/7*u-1/10*u^2+5/2*u^3+7*u^4-27/100
  have hf : y*F ≤ 39/100*u^2-9/20*u^4 := by
    rcases le_total F 0 with h|h
    · refine (mul_nonpos_of_nonneg_of_nonpos hy h).trans ?_
      have ha : 0 ≤ 39/100-9/20*u^2 := by linarith only [hh,hu,hy]
      linarith only [mul_nonneg ha (sq_nonneg u)]
    have hn : 10*y ≤ 1-8*u^2 := by linarith only [hh,hu]
    have hb := mul_le_mul_of_nonneg_right hn h
    unfold F at hb ⊢
    linarith only [hb,sixth (show 0 ≤ u from Real.sqrt_nonneg w)]
  have hp : 0 ≤ y*u^2*(1-10*y-8*u^2) :=
    mul_nonneg (by positivity) (by linarith only [hh,hu])
  change 16/7*y*u+3/5*x*w+5/2*y*w*u ≤ wide y w
  rw [wide,← hu]
  unfold F at hf
  linarith only [hp,hf,mul_le_mul_of_nonneg_right ho (sq_nonneg u)]

theorem wideEnvelope_parts (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hh : P ≤ a+b+c) (ha : 49*a^2 ≤ 256*y^2*w)
    (hb : 25*b^2 ≤ 9*y*w^2) (hc : 4*c^2 ≤ 25*y^2*w^3) :
    P ≤ wideEnvelope y w := by
  have A : a ≤ 16/7*y*Real.sqrt w := by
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

#print axioms sixth
#print axioms wideEnvelope_bound
#print axioms wideEnvelope_parts

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
