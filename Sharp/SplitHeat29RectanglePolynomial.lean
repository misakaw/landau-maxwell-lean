module
public import Sharp.SplitHeat29RectangleCompare
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

def poly (j w s : ℝ) :=
  1-2*(1+j)*s+(1+j)*(1+2*j)*s^2-2*j*(1+j)*(1+2*j)*s^3/3-j*w*s^4

def residual (j w s : ℝ) :=
  2*j*s^3*(2*(1+j)*(1-4*j^2)/3-(4-(2-2*j)*s)*w)

theorem poly_ode (j w t : ℝ) :
    HasDerivAt (fun z => poly j w (scale z))
      (residual j w (scale t)-4*(1+j)*poly j w (scale t)) t := by
  have h := Chord.scale_ode t
  apply (((((h.const_mul (2*(1+j))).const_sub 1).add
    ((h.pow 2).const_mul ((1+j)*(1+2*j)))).sub
      (((h.pow 3).const_mul (2*j*(1+j)*(1+2*j))).div_const 3)).sub
        ((h.pow 4).const_mul (j*w))).congr_deriv
  unfold residual poly
  norm_num
  ring

theorem common (hj : j ∈ Icc (0:ℝ) (1/3)) :
    (1+j)*(1-4*j^2) ∈ Icc (20/27:ℝ) (17/16) := by
  have h := mul_nonneg hj.1 (sub_nonneg.mpr hj.2)
  constructor
  · nlinarith only [hj.2,h,mul_nonneg hj.1 h]
  · nlinarith only [sq_nonneg (j-1/8),pow_nonneg hj.1 3]

theorem barriers (hj : j ∈ Icc (0:ℝ) (1/3)) (hs : s ∈ Icc (0:ℝ) (1/3)) :
    residual j (1/4) s ≤ 0 ∧ 0 ≤ residual j (1/10) s := by
  have hh : (2-2*j)*s ∈ Icc (0:ℝ) (2/3) :=
    ⟨mul_nonneg (by linarith [hj.2]) hs.1,
      by nlinarith only [mul_nonneg hj.1 hs.1,hs.2]⟩
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hj.1) (pow_nonneg hs.1 3)
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hp (by linarith only [(common hj).2,hh.2]),
    mul_nonneg hp (by linarith only [(common hj).1,hh.1])⟩

#print axioms poly_ode
#print axioms barriers

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
