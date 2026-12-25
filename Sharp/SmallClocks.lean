module
public import Sharp.CurveCertificates
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem clocks_two (t : ℝ) :
    fisherClock 2 t = (1+2*(1-scale t)/3+(1-scale t)^2/3)*scale t^2 ∧
    heatRatio 2 t = 2*(1-scale t)^2 := by
  have hr : thermalFactor 2 t = Real.exp (-2*t)^4 := by
    rw [thermalFactor, ← Real.exp_natCast_mul]
    norm_num [relaxationRate,order]
    ring_nf
  have he : Real.exp (-2*t)*Real.exp (2*t) = 1 := by
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  rw [fisherClock,heatRatio,hr]
  norm_num [order,scale]
  constructor
  · ring
  rw [← neg_mul]
  rw [show Real.exp (-2*t)^4 * Real.exp (2*t)^2 =
      Real.exp (-2*t)^2 * (Real.exp (-2*t)*Real.exp (2*t))^2 by ring,he]
  ring

theorem clocks_three (t : ℝ) :
    fisherClock 3 t = (1+(1-scale t)/2)*scale t^2 ∧
    heatRatio 3 t = 3*(1-scale t)/2 := by
  have hr : thermalFactor 3 t = Real.exp (-2*t)^3 := by
    rw [thermalFactor,← Real.exp_natCast_mul]
    norm_num [relaxationRate,order]
    ring_nf
  have he : Real.exp (-2*t)*Real.exp (2*t) = 1 := by
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  rw [fisherClock,heatRatio,hr]
  norm_num [order,scale]
  constructor
  · ring
  rw [← neg_mul]
  rw [show Real.exp (-2*t)^3 * Real.exp (2*t)^2 =
      Real.exp (-2*t) * (Real.exp (-2*t)*Real.exp (2*t))^2 by ring,he]
  ring

#print axioms clocks_two
#print axioms clocks_three

end
end Landau.Sharp
