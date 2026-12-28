module
public import Sharp.PlaneODE28HasDeriv
public import Sharp.PlaneCert28Barrier

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PlaneAxis

/-- The explicit rank-one scalar models solve the exact coupled equations
on every positive interval, with no cutoff or extra endpoint hypothesis. -/
theorem model_stateEquation (T : ℝ) : StateEquation hotModel coldModel T := by
  intro t ht
  exact ⟨hotModel_ode ht.1,coldModel_ode ht.1⟩

#print axioms model_stateEquation

end PlaneAxis

end
end Landau.Sharp
