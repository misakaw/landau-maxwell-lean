module
public import Sharp.BlurAdjusted28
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


def Innovation (E : Experiment d) (A : Cloud ι d) (b : ℝ)
    (Y : Sample d → Space d) (u : ι → Space d → ℝ) : Prop :=
  ∀ i, Mean (space E A.start b) (b*tagInfo A u i) (fun p => U A Y u i p * p.2 i)

def cost (H : Interpolation ρ μ a δ) (t : ℝ) (j i : Fin d) (c B I : ℝ) :=
  (clockVarHalf μ t i + c * sideMix μ j i t t)/clockVar μ t i +
  (heatSpeed t - B)*(δ*scale t)*(I - 1/clockVar μ t i) +
  Real.sqrt (I - 1/clockVar μ t i) *
    Real.sqrt ((1-δ)*clockResidual H.dim H.ref t i B + extra μ δ t j i c B)

variable (H : Interpolation ρ A.start a δ)
include H

theorem Interpolation.unit_center (E : Experiment d) (hδ : 0 < δ) (ht : 0 < t)
    (hu : TagLogs A t u) (i : Fin d) :
    Mean (space E A.start (δ*scale t)) 1 (fun p =>
      U A (output E ρ a t) u i p * (centered E ρ a t p.1 i + p.2 i)) := by
  have hf := H.family E hδ ht hu
  have hh := (hf.coordinate i).sub (hf.orthogonal i (fun z => Real.exp (-2*t)*z i))
  rw [sub_zero] at hh
  refine hh.congr ?_
  intro p
  change U _ _ _ _ p * (p.2 i + position E ρ a t p.1 i) - _ = _
  simp only [centered,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable (j : Fin d) (hside : SideLaw E ρ A.start j)
include hside

theorem Interpolation.coordinate_cost (hv : VelocityLimit E ρ A.start a t V)
    (hδ : 0 < δ) (ht : 0 < t) (hu : TagLogs A t u)
    (hg : Innovation E A (δ*scale t) (output E ρ a t) u) (i : Fin d) (c B : ℝ) :
    (∫ p, U A (output E ρ a t) u i p * lift (corrected E ρ t j V c) (heatSpeed t) p i
      ∂space E A.start (δ*scale t)) ≤ cost H t j i c B (tagInfo A u i) := by
  have := H.input.prob
  have hf := H.family E hδ ht hu
  have hs := (scale_range ht).1
  have he := H.center_square E ht i
  have hm : width ρ δ t i = clockVar A.start t i - δ*scale t :=
    eq_sub_of_add_eq (H.width_total t i)
  rw [hm] at he
  have hp := projected hf.1 i (heatSpeed t) B (clockVar_pos H.dim H.input ht i)
    (hf.mem i) (centered_mem E H.dim H.ref H.input H.pos ht i)
    (H.corrected_mem hv ht j c i) (hf.energy i) (H.unit_center E hδ ht hu i)
    (hg i) he (H.adjusted_cov j hside hv ht i c) (H.adjusted_residual j hside hv ht i c B)
  have hb : half ρ δ t i + c*sideMix A.start j i t t + δ*scale t * heatSpeed t =
      clockVarHalf A.start t i + c*sideMix A.start j i t t := by
    rw [← H.half_total,heatSpeed]
    field_simp
    ring
  rw [hb] at hp
  exact hp

theorem Interpolation.signed_price (hδ : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hn : MomentFlow ν) (he : ν 0 = A.start)
    (hg : Innovation E A (δ*scale t) (output E ρ a t) (tagLogKernel A 0 t))
    (c : ℝ) (B : Space d) :
    dissipationAt ν t ≤ (∑ i, cost H t j i c (B i) (tagInfo A (tagLogKernel A 0 t) i)) +
      c * deriv (Shift.cloudEnergy A j t) 1 := by
  obtain ⟨V,hv⟩ := H.derivative E ht
  refine (H.corrected_work hv hδ ht ht' hn he j c).trans (add_le_add_left ?_ _)
  exact Finset.sum_le_sum fun i _ =>
    H.coordinate_cost j hside hv hδ ht (Shift.actual_logs H.dim H.input ht) hg i c (B i)

#print axioms Interpolation.signed_price

end Blur

end
end Landau.Sharp
