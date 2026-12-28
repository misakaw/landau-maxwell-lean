module
public import Sharp.BlurSpeed28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}
    {V : World d → Space d} {i : Fin d}

variable (H : Interpolation ρ μ a δ)
include H


/-- The parts of the centered variance and half derivative coming
from the scaled reference process. -/
def width (ρ : Measure (Space d)) (δ t : ℝ) (i : Fin d) :=
  (1-δ)*clockVar ρ t i + δ*(Real.exp (-2*t)-Real.exp (-2*t)^2)

def half (ρ : Measure (Space d)) (δ t : ℝ) (i : Fin d) :=
  (1-δ)*clockVarHalf ρ t i + δ*(-Real.exp (-2*t)+2*Real.exp (-2*t)^2)

def rotationCost (t B : ℝ) :=
  Real.exp (-2*t)*(1+1/(2*t)) - 4*Real.exp (-2*t)^2 -
    2*B*(-Real.exp (-2*t)+2*Real.exp (-2*t)^2) + B^2*(Real.exp (-2*t)-Real.exp (-2*t)^2)

theorem Interpolation.center_square (E : Experiment d) (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) (width ρ δ t i) (fun p => (centered E ρ a t p i)^2) := by
  have h := ((H.square E ht i).sub ((H.label E ht i).scale (2*Real.exp (-2*t)))).add
    ((clock_label_square E H.input i).scale (Real.exp (-2*t)^2))
  refine (h.change_value ?_).congr ?_
  · rw [width,clockVar,H.diag,H.blend]
    ring
  · intro p
    simp only [centered,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

omit [NeZero d] in
theorem Interpolation.width_total (t : ℝ) (i : Fin d) :
    width ρ δ t i + δ * scale t = clockVar μ t i := by
  unfold width clockVar clockTemp scale
  rw [H.diag,H.blend]
  ring

omit [NeZero d] in
theorem Interpolation.half_total (t : ℝ) (i : Fin d) :
    half ρ δ t i + δ * Real.exp (-2*t) = clockVarHalf μ t i := by
  unfold half clockVarHalf clockTemp
  rw [H.diag,H.blend]
  ring

variable (hv : VelocityLimit E ρ μ a t V)
include hv

theorem Interpolation.center_cov (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) (half ρ δ t i) (fun p =>
      centered E ρ a t p i * clockCenteredV V t p i) := by
  have h := (((H.speed_position hv ht i).add
    ((H.label E ht i).scale (2*Real.exp (-2*t)))).sub
    ((H.speed_label hv ht i).scale (Real.exp (-2*t)))).sub
    ((clock_label_square E H.input i).scale (2*Real.exp (-2*t)^2))
  refine (h.change_value ?_).congr ?_
  · rw [half,clockVarHalf,H.diag,H.blend]
    ring
  · intro p
    simp only [centered,clockCenteredV,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem Interpolation.residual (ht : 0 < t) (i : Fin d) (B : ℝ) :
    Mean (E.P.prod μ) ((1-δ)*clockResidual H.dim H.ref t i B + δ*rotationCost t B)
      (fun p => (clockCenteredV V t p i-B*centered E ρ a t p i)^2) := by
  have hx := ((H.speed_square hv ht i).add
    ((H.speed_label hv ht i).scale (4*Real.exp (-2*t)))).add
    ((clock_label_square E H.input i).scale (4*Real.exp (-2*t)^2))
  have h := (hx.sub ((H.center_cov hv ht i).scale (2*B))).add
    ((H.center_square E ht i).scale (B^2))
  refine (h.change_value ?_).congr ?_
  · rw [Interpolation.speed,clockResidual,rotationCost,H.diag,H.blend,half,width]
    ring
  · intro p
    unfold clockCenteredV
    ring

#print axioms Interpolation.residual
#print axioms Interpolation.width_total
#print axioms Interpolation.half_total

end Blur

end
end Landau.Sharp
