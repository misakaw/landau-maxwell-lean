module
public import Sharp.BlurMotion28
public import Sharp.BlurPairLimit28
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
    {V : World d → Space d} {ι : Type*} [Fintype ι] {A : Cloud ι d}
    {u : ι → Space d → ℝ} {i j : Fin d}

variable {c B : ℝ}


def SideLaw (E : Experiment d) (ρ μ : Measure (Space d)) (j : Fin d) : Prop :=
  ∀ i s t, 0 < s → 0 < t → Mean (E.P.prod μ) (sideMix μ j i s t)
    (fun p => Shift.sideCentered E ρ j s p i * Shift.sideCentered E ρ j t p i)

def extra (μ : Measure (Space d)) (δ t : ℝ) (j i : Fin d) (c B : ℝ) :=
  δ*rotationCost t B + 2*c*(sideHalf μ j i t - B*sideMix μ j i t t) + c^2*sideMix μ j i t t

variable (H : Interpolation ρ A.start a δ)
include H

variable (j : Fin d) (hside : SideLaw E ρ A.start j)
include hside

theorem Interpolation.center_side (i : Fin d) (hu : 0 < s) (ht : 0 < t) :
    Mean (E.P.prod A.start) (sideMix A.start j i s t)
      (fun p => centered E ρ a s p i * Shift.sideCentered E ρ j t p i) := by
  have h := Shift.centered_mixed E H.dim H.ref H.input j i a s t H.pos hu ht
  rwa [(hside i s t hu ht).value] at h

variable (hv : VelocityLimit E ρ A.start a t V)
include hv

theorem Interpolation.velocity_side (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod A.start) (sideHalf A.start j i t)
      (fun p => clockCenteredV V t p i * Shift.sideCentered E ρ j t p i) :=
  H.center_limit hv ht i (Shift.sideCentered_mem_general E H.dim H.ref H.input j i t ht)
    (side_derivative A.start j i ht) (fun _ hu => H.center_side j hside i hu ht)

theorem Interpolation.adjusted_cov (ht : 0 < t) (i : Fin d) (c : ℝ) :
    Mean (E.P.prod A.start) (half ρ δ t i + c*sideMix A.start j i t t)
      (fun p => centered E ρ a t p i * corrected E ρ t j V c p i) := by
  refine ((H.center_cov hv ht i).add ((H.center_side j hside i ht ht).scale c)).congr ?_
  intro p
  unfold corrected
  ring

theorem Interpolation.adjusted_residual (ht : 0 < t) (i : Fin d) (c B : ℝ) :
    Mean (E.P.prod A.start) ((1-δ)*clockResidual H.dim H.ref t i B +
      extra A.start δ t j i c B)
      (fun p => (corrected E ρ t j V c p i-B*centered E ρ a t p i)^2) := by
  have hz := (hside i t t ht ht).scale (c^2)
  have hw := ((H.velocity_side j hside hv ht i).sub
    ((H.center_side j hside i ht ht).scale B)).scale (2*c)
  have hx := ((H.residual hv ht i B).add hw).add hz
  refine (hx.change_value ?_).congr ?_
  · rw [extra]
    ring
  intro p
  unfold corrected
  ring

#print axioms Interpolation.adjusted_residual

end Blur

end
end Landau.Sharp
