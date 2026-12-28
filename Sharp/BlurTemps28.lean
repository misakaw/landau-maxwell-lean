module
public import Sharp.BlurTwo28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}


theorem thermal (hu : u = Real.exp (-2*t)) : thermalFactor 2 t = u^4 := by
  rw [PlaneAxis.thermal_two,PlaneAxis.R,hu]
  rw [show -8*t = -2*t+ -2*t+ -2*t+ -2*t by ring]
  simp only [Real.exp_add]
  ring

theorem hot_var (hu : u = Real.exp (-2*t)) (hj : δ = diffusivity η j) :
    clockVar η t j = (1-δ)*(1-u^2)^2 + δ*(1-u^2) := by
  rw [clockVar,clockTemp,thermal hu,← hu,temp_two hj]
  ring

theorem cold_var (hs : Standard η) (hu : u = Real.exp (-2*t))
    (hj : δ = diffusivity η j) (hi : i ≠ j) :
    clockVar η t i = (1-δ)*(1-u^4) + δ*(1-u^2) := by
  rw [clockVar,clockTemp,thermal hu,← hu,plane_side hs j i hi,← hj]
  ring

theorem hot_half (hu : u = Real.exp (-2*t)) (hj : δ = diffusivity η j) :
    clockVarHalf η t j = (1-δ)*(4*u^2*(1-u^2)) + δ*(2*u^2) := by
  rw [clockVarHalf,clockTemp,thermal hu,← hu,temp_two hj]
  norm_num [relaxationRate,order]
  ring

theorem cold_half (hs : Standard η) (hu : u = Real.exp (-2*t))
    (hj : δ = diffusivity η j) (hi : i ≠ j) :
    clockVarHalf η t i = (1-δ)*(4*u^4) + δ*(2*u^2) := by
  rw [clockVarHalf,clockTemp,thermal hu,← hu,plane_side hs j i hi,← hj]
  norm_num [relaxationRate,order]
  ring

theorem hot_project (hu : u = Real.exp (-2*t)) (j : Fin 2) :
    clockProjection (Moving.frame j) t j = hot u := by
  have hz := (Moving.base j).symm
  rw [clockProjection,hot_var hu hz,hot_half hu hz,hot,lag]
  by_cases he : 1-u^2 = 0
  · simp [he]
  simp only [sub_zero,one_mul,zero_mul,add_zero]
  field_simp

theorem cold_project (hu : u = Real.exp (-2*t)) (hi : i ≠ j) :
    clockProjection (Moving.frame j) t i = cold u := by
  have hz := (Moving.base j).symm
  have hs : Standard (Moving.frame j) := Beams.standard j
  rw [clockProjection,cold_var hs hu hz hi,cold_half hs hu hz hi,cold,transverse]
  ring

#print axioms hot_var
#print axioms cold_var
#print axioms hot_project
#print axioms cold_project

end Blur.Plane

end
end Landau.Sharp
