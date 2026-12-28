module
public import Sharp.PlaneCert28Beam
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneMix

open Landau.Dynamics Landau.Velocity.Atom PlaneAxis

variable {ρ : Measure (Space 2)} {ξ : Curve 2} {z : ℝ} {j i : Fin 2}


/-- Here z denotes the initial diffusivity in a single coordinate.
In dimension two the other diffusivity is 2-z. -/
def blend (z a b : ℝ) := (1-z/2)*a+(z/2)*b

def variance (z t : ℝ) := blend z (C t) (E t)
def halfRate (z t : ℝ) := blend z (4*((u t)^2 - R t)) (4*R t)
def projection (z t : ℝ) := halfRate z t / variance z t

def lower (z t : ℝ) := PlaneAxis.s t - (1-z)*B t

def information (z t : ℝ) :=
  (PlaneAxis.s t+(1-z)*M t)/(lower z t*lower (2-z) t)

def excess (z t : ℝ) := information z t - 1/variance z t

theorem other (hs : Standard ρ) (hi : i ≠ j) :
    diffusivity ρ i = 2-diffusivity ρ j := by
  rw [diffusivity,Blur.plane_side hs j i hi]
  norm_num [order]

theorem weights (hs : Standard ρ) (hi : i ≠ j) (k : Fin 2) :
    diagonal ρ k = blend (diffusivity ρ j)
      (diagonal (Moving.frame j) k) (diagonal (Moving.frame i) k) := by
  rw [Blur.frame_diag,Blur.frame_diag]
  by_cases hk : k=j
  · subst k
    norm_num [hi.symm,blend,Blur.Plane.temp_two (η:=ρ) (j:=j) rfl]
    ring
  have he : k=i := by omega
  subst k
  rw [Blur.plane_side hs j _ hi]
  norm_num [hi,blend]

theorem variance_eq (ρ : Measure (Space 2)) (i : Fin 2) (t : ℝ) :
    clockVar ρ t i = variance (diffusivity ρ i) t := by
  rw [variance,blend,clockVar,clockTemp,thermal_two,C,E,u,Blur.Plane.temp_two rfl]
  ring

theorem half_eq (ρ : Measure (Space 2)) (i : Fin 2) (t : ℝ) :
    clockVarHalf ρ t i = halfRate (diffusivity ρ i) t := by
  rw [halfRate,blend,clockVarHalf,clockTemp,thermal_two,u,Blur.Plane.temp_two rfl]
  norm_num [relaxationRate,order]
  ring

theorem projection_eq (ρ : Measure (Space 2)) (i : Fin 2) (t : ℝ) :
    clockProjection ρ t i = projection (diffusivity ρ i) t := by
  rw [clockProjection,variance_eq,half_eq,projection]

theorem lower_eq (z t : ℝ) : bandClock 2 z t = lower z t := by
  rw [bandClock,fisher_two,lower]
  unfold PlaneAxis.s u
  ring

theorem info_eq (ρ : Measure (Space 2)) (i : Fin 2) (t : ℝ) :
    chordInfo ρ (diffusivity ρ i) (2-diffusivity ρ i) t i =
      information (diffusivity ρ i) t := by
  rw [chordInfo,lower_eq,lower_eq,Chord.meanWidth,angular_two,Chord.offset,information]
  congr 1
  unfold lower scale PlaneAxis.s u
  ring

#print axioms weights
#print axioms info_eq

end PlaneMix

end
end Landau.Sharp
