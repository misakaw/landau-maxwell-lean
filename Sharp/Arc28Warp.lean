module
public import Sharp.Arc28Transport
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


def axialFactor (a r : ℝ) := (1+(r-a)/2)/r
def sideFactor (a r : ℝ) := (1+3*(r-a)/4)/Real.sqrt r

theorem axial_at (x : ℝ) : axialFactor x x = 1/x := by simp [axialFactor]
theorem side_at (x : ℝ) : sideFactor x x = 1/Real.sqrt x := by simp [sideFactor]

theorem axial_varies (hx : x ∈ Ioc (0:ℝ) (3/25)) (hz : z ≠ 0) :
    Speed x z (axialFactor x) (-z*j₁ (rootQ x)/x^2) := by
  have hi := Speed.self (x:=x) hz
  apply (((Speed.const 1).add ((hi.sub (Speed.const x)).div_const 2)).div hi hx.1.ne').change
  rw [j₁,loss_root hx.2]
  ring

theorem side_varies (hx : x ∈ Ioc (0:ℝ) (3/25)) (hz : z ≠ 0) :
    Speed x z (sideFactor x) (-z*j₂ (rootQ x)/(x*Real.sqrt x)) := by
  have hi := Speed.self (x:=x) hz
  have hp := hx.1
  have hs := Real.sqrt_pos.mpr hp
  have hd := (Speed.const 1).add (((hi.sub (Speed.const x)).scale 3).div_const 4)
  apply (hd.div (hi.sqrt hp.ne') hs.ne').change
  rw [j₂,loss_root hx.2,Real.sq_sqrt hp.le]
  field_simp
  nlinarith only [congrArg (fun t => 3*z*t) (Real.sq_sqrt hp.le)]

theorem axial_acts (hx : x ∈ Ioc (0:ℝ) (3/25)) (hz : z ≠ 0) :
    Speed x z (fun r => axialFactor x r*Real.sqrt r)
      (-z*(j₁ (rootQ x)-1/2)/(x*Real.sqrt x)) := by
  have hp := hx.1
  have hs := Real.sqrt_pos.mpr hp
  apply ((axial_varies hx hz).mul ((Speed.self hz).sqrt hp.ne')).change
  rw [axial_at]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

theorem side_acts (hx : x ∈ Ioc (0:ℝ) (3/25)) (hz : z ≠ 0) :
    Speed x z (fun r => sideFactor x r*Real.sqrt r)
      (-z*(j₂ (rootQ x)-1/2)/x) := by
  have hp := hx.1
  have hs := Real.sqrt_pos.mpr hp
  apply ((side_varies hx hz).mul ((Speed.self hz).sqrt hp.ne')).change
  rw [side_at]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

theorem axial_sqrt (hx : 0 < x) : axialFactor x x*Real.sqrt x = 1/Real.sqrt x := by
  rw [axial_at,div_mul_eq_mul_div,one_mul,div_eq_div_iff hx.ne' (Real.sqrt_pos.mpr hx).ne',
    one_mul,← sq,Real.sq_sqrt hx.le]

theorem side_sqrt (hx : 0 < x) : sideFactor x x*Real.sqrt x = 1 := by
  rw [side_at,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hx).ne']

#print axioms axial_acts
#print axioms side_acts

end Arc

end
end Landau.Sharp
