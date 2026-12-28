module
public import Sharp.BlurSample28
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


def signal (E : Experiment d) (ρ : Measure (Space d)) (a t : ℝ)
    (p : World d) : Space d := clockPosition E ρ t (p.1,a⁻¹ • p.2)

def output (E : Experiment d) (ρ : Measure (Space d)) (a t : ℝ)
    (p : Sample d) : Space d := p.2 + position E ρ a t p.1

def move (E : Experiment d) (ρ : Measure (Space d)) (a b δ t : ℝ)
    (p : Sample d) : Space d := ratio b (δ*scale t) • p.2 + position E ρ a t p.1

theorem move_self (E : Experiment d) (ρ : Measure (Space d)) (a : ℝ)
    (hb : 0 < δ*scale t) :
    move E ρ a (δ*scale t) δ t = output E ρ a t := by
  funext p
  rw [move,output,ratio_self hb,one_smul]

theorem reading (E : Experiment d) (A : Cloud ι d) (k : ι)
    (hd : 2 ≤ d) (hr : Standard ρ) (a : ℝ) (ht : 0 < t) :
    MeasurePreserving (signal E ρ a t) (A.atAtom E k)
      (tagLaw ρ (a⁻¹ • A.z k) 1 t) := by
  have hf : Measurable (fun p : World d => (p.1,a⁻¹ • p.2)) := by fun_prop
  have hm : Measurable (signal E ρ a t) := (clock_meas E ρ t).comp hf
  refine ⟨hm,?_⟩
  rw [Cloud.atAtom_eq,Measure.map_map hm (by fun_prop)]
  exact (point_law E hd hr (a⁻¹ • A.z k) ht).map_eq

variable (H : Interpolation ρ A.start a δ)
include H

theorem Interpolation.moving_law (E : Experiment d) (k : ι) (hb : 0 < b)
    (hδ : 0 < δ) (ht : 0 < t) :
    MeasurePreserving (move E ρ a b δ t) (sectionLaw E A k b) (tagFlow A k t) := by
  have := clock_atAtom_prob E A k
  have hy := reading E A k H.dim H.ref a ht
  have := clock_map_prob hy
  rw [tagFlow,H.positive hδ _ ht]
  exact observed hy a hb (mul_pos hδ (scale_range ht).1)

theorem Interpolation.output_law (E : Experiment d) (k : ι)
    (hδ : 0 < δ) (ht : 0 < t) :
    MeasurePreserving (output E ρ a t) (sectionLaw E A k (δ*scale t)) (tagFlow A k t) := by
  have hb := mul_pos hδ (scale_range ht).1
  rw [← move_self E ρ a hb]
  exact H.moving_law E k hb hδ ht

theorem Interpolation.fields (E : Experiment d) (k : ι) (hδ : 0 < δ) (ht : 0 < t)
    (hu : TagLogs A t u) :
    MeasurePreserving (output E ρ a t) (sectionLaw E A k (δ*scale t)) (law (u k)) :=
  (hu k).2 ▸ H.output_law E k hδ ht

#print axioms Interpolation.moving_law
#print axioms Interpolation.fields

end Blur

end
end Landau.Sharp
