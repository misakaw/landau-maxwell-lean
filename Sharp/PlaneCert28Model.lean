module
public import Sharp.PlaneCert28Initial
public import Sharp.PlaneMix28Application
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

open Landau.Dynamics Landau.Velocity.Atom

theorem reference_models (ht : 0 < t) :
    t^2*reference 0 t = hotModel t ∧ t^2*reference 1 t = coldModel t := by
  have hs : Standard (Moving.frame (0 : Fin 2)) := Beams.standard _
  have hc : diffusivity (Moving.frame (0 : Fin 2)) 1 = 2 := by
    rw [Moving.other (by decide : (1 : Fin 2) ≠ 0)]
    norm_num [order]
  exact ⟨rankHotState_eq_model hs ht (Moving.base _) hc,
    rankColdState_eq_model hs ht (Moving.base _) hc⟩

theorem strict_reference (ht : 0 < t) (hu : chi t ≤ 1/5)
    (hs : StateEquation hotModel coldModel t) :
    t^2*reference 0 t < linPbar (chi t) (remainder t) ∧
    t^2*reference 1 t < linQbar (chi t) (remainder t) := by
  rw [(reference_models ht).1,(reference_models ht).2]
  exact models_barrier ht hu hs

theorem comparison_of_model (hs : ∀ T, StateEquation hotModel coldModel T) :
    PlaneMix.BeamComparison := by
  intro t ht hu
  obtain ⟨hp,hq⟩ := strict_reference ht hu (hs t)
  exact ⟨hp.le,hq.le⟩

#print axioms reference_models
#print axioms comparison_of_model

end PlaneAxis

end
end Landau.Sharp
