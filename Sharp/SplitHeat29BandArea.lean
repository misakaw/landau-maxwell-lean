module
public import Sharp.SplitHeat29RectangleShift
public import Sharp.Pack29BandEval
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

namespace Band
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreBand
open Rectangle

def area (x y j w : ℝ) :=
  b0 y j w*x^1/1+
    b1 y j w*x^2/2+
    b2 y j w*x^3/3+
    b3 y j w*x^4/4+
    b4 y j w*x^5/5+
    b5 y j w*x^6/6+
    b6 y j w*x^7/7+
    b7 y j w*x^8/8

theorem origin (y j w : ℝ) : area 0 y j w = 0 := by simp [area]

theorem total (y j w : ℝ) :
    area 1 y j w = Digits.Vector.CoreBand.mean y j w := by
  simp [area,Digits.Vector.CoreBand.mean]

theorem area_deriv (x y j w : ℝ) : HasDerivAt (fun z => area z y j w)
    (charge x y j w) x := by
  have h := hasDerivAt_id' x
  apply ((((((((((h.pow 1).const_mul (b0 y j w)).div_const 1).add
    (((h.pow 2).const_mul (b1 y j w)).div_const 2)).add
    (((h.pow 3).const_mul (b2 y j w)).div_const 3)).add
    (((h.pow 4).const_mul (b3 y j w)).div_const 4)).add
    (((h.pow 5).const_mul (b4 y j w)).div_const 5)).add
    (((h.pow 6).const_mul (b5 y j w)).div_const 6)).add
    (((h.pow 7).const_mul (b6 y j w)).div_const 7)).add
    (((h.pow 8).const_mul (b7 y j w)).div_const 8)).congr_deriv
  unfold charge
  norm_num
  ring

def H0 (y t : ℝ) :=
  let c := Orbit.clock.c t
  let U := 1-y
  U^2/(2*y^2)*((2/U^2+2/U-5/2)*(c-1)-(2/U)*(c^2-1)+(c^3-1)/2+2*scale t)

def base (y t : ℝ) :=
  let c := Orbit.clock.c t
  let U := 1-y
  2/U^2+2/U-4*c/U+3*c^2/2-5/2+2*(1-scale t)^2

theorem c_deriv (t : ℝ) :
    HasDerivAt Orbit.clock.c (2*Orbit.clock.c t) t := by
  change HasDerivAt (fun s => Real.exp (2*s)) (2*Real.exp (2*t)) t
  exact (((hasDerivAt_id' t).const_mul 2).exp).congr_deriv (by ring)

theorem H0_deriv (y t : ℝ) :
    HasDerivAt (H0 y) ((1-y)^2/(y^2)*Orbit.clock.c t*base y t) t := by
  let U := 1-y
  have h := c_deriv t
  apply ((((((h.sub_const 1).const_mul (2/U^2+2/U-5/2)).sub
    (((h.pow 2).sub_const 1).const_mul (2/U))).add
    (((h.pow 3).sub_const 1).div_const 2)).add
    ((Chord.scale_ode t).const_mul 2)).const_mul (U^2/(2*y^2))).congr_deriv
  have he : Orbit.clock.c t*(1-scale t) = 1 := by
    change Real.exp (2*t)*(1-(1-Real.exp (-2*t))) = 1
    rw [sub_sub_cancel,← Real.exp_add,show 2*t + -2*t=0 by ring,Real.exp_zero]
  have he' : (1-scale t) = Orbit.clock.c t*(1-scale t)^2 := by
    rw [sq,← mul_assoc,he,one_mul]
  unfold base
  dsimp [U]
  norm_num
  linear_combination 2/y^2*(1-y)^2 * he'

#print axioms area_deriv
#print axioms H0_deriv

end Band

end SplitHeat
end Dual
end
end Landau.Sharp
