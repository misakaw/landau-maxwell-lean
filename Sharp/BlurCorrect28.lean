module
public import Sharp.BlurDilation28
public import Sharp.BlurProjected28
public import Sharp.ScaleCov28Mixed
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


/-- Change the time velocity by a transverse dilation and center by the
known motion of the input label. -/
def corrected (E : Experiment d) (ρ : Measure (Space d)) (t : ℝ) (j : Fin d)
    (V : World d → Space d) (c : ℝ) (p : World d) : Space d :=
  fun i => clockCenteredV V t p i + c * Shift.sideCentered E ρ j t p i

variable (H : Interpolation ρ A.start a δ)
include H

variable (hv : VelocityLimit E ρ A.start a t V)
include hv

theorem Interpolation.corrected_mem (ht : 0 < t) (j : Fin d) (c : ℝ) (i : Fin d) :
    MemLp (fun p => corrected E ρ t j V c p i) 2 (E.P.prod A.start) :=
  ((hv.1 i).add ((clock_label_mem E H.input i).const_mul (2*Real.exp (-2*t)))).add
    ((Shift.sideCentered_mem_general E H.dim H.ref H.input j i t ht).const_mul c)

theorem Interpolation.adjust (hδ : 0 < δ) (ht : 0 < t) (hu : TagLogs A t u)
    (j : Fin d) (c : ℝ) :
    pair E A (δ*scale t) (output E ρ a t) u (lift (corrected E ρ t j V c) (heatSpeed t)) =
      pair E A (δ*scale t) (output E ρ a t) u (lift V (heatSpeed t)) +
      c * pair E A (δ*scale t) (output E ρ a t) u (side E ρ t j) := by
  have := H.input.prob
  have hf := H.family E hδ ht hu
  let Q := space E A.start (δ*scale t)
  let S := U A (output E ρ a t) u
  let Z := lift V (heatSpeed t)
  let W := side E ρ t j
  unfold pair
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : MemLp (fun p => Z p i) 2 Q := lift_mem hf.1 i (hv.1 i) (heatSpeed t)
  have hw : MemLp (fun p => W p i) 2 Q :=
    sample_mem hf.1 (fun k => side_section_mem E A H.dim H.ref ht hf.1 j k i)
  have h₁ : Mean Q (∫ p, S i p*Z p i ∂Q) (fun p => S i p*Z p i) :=
    ⟨(hf.mem i).integrable_mul hz,rfl⟩
  have h₂ : Mean Q (∫ p, S i p*W p i ∂Q) (fun p => S i p*W p i) :=
    ⟨(hf.mem i).integrable_mul hw,rfl⟩
  have h₃ := hf.orthogonal i (fun z => 2*Real.exp (-2*t)*z i -
    c*Real.exp (-2*t)*Shift.off j z i)
  have hx := (h₁.add (h₂.scale c)).add h₃
  rw [add_zero] at hx
  refine (hx.congr ?_).value
  intro p
  simp only [lift,corrected,clockCenteredV,Shift.sideCentered,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Z,W,S,side]
  ring

theorem Interpolation.corrected_work (hδ : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hn : MomentFlow ν) (he : ν 0 = A.start) (j : Fin d) (c : ℝ) :
    dissipationAt ν t ≤ pair E A (δ*scale t) (output E ρ a t) (tagLogKernel A 0 t)
      (lift (corrected E ρ t j V c) (heatSpeed t)) + c * deriv (Shift.cloudEnergy A j t) 1 := by
  have hu := Shift.actual_logs H.dim H.input ht
  rw [H.adjust hv hδ ht hu j c,H.dilation E hδ ht ht' j,mul_neg,add_neg_cancel_right]
  exact H.work hv hδ ht hn he hu

#print axioms Interpolation.corrected_work

end Blur

end
end Landau.Sharp
