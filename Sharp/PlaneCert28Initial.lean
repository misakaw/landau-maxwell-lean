module
public import Sharp.PlaneODE28Deriv
public import Sharp.PlaneCert28Maximum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

/-- The cold projection term also has a removable continuation at time zero.
The identity is valid there with the total-field convention on division. -/
theorem cold_thermal (t : ℝ) :
    16*t^2*(R t)^2/E t = 64*R t*thermalKernel (t/2) := by
  by_cases ht : t = 0
  · simp [ht,thermalKernel]
  have hr : R t ≠ 0 := Real.exp_ne_zero _
  have he : Real.exp (16*(t/2))-1 = E t / R t := by
    rw [eq_div_iff hr,sub_mul,one_mul,E]
    congr 1
    rw [R,← Real.exp_add,show 16*(t/2)+ -8*t = 0 by ring,Real.exp_zero]
  rw [thermalKernel_eq _ (by exact div_ne_zero ht (by norm_num)),he,div_div_eq_mul_div]
  ring

theorem model_initial : hotModel 0 = 0 ∧ coldModel 0 = 0 := by
  norm_num [hotModel,coldModel,u,integralPlus,integralMinus]

theorem models_continuous : Continuous hotModel ∧ Continuous coldModel := by
  have hp : Continuous integralPlus :=
    continuous_iff_continuousAt.mpr fun t => (integralPlus_hasDerivAt t).continuousAt
  have hm : Continuous integralMinus :=
    continuous_iff_continuousAt.mpr fun t => (integralMinus_hasDerivAt t).continuousAt
  have hu : Continuous u := by unfold u;fun_prop
  have hr : Continuous R := by unfold R;fun_prop
  have hk := thermalKernel_continuous
  constructor
  · unfold hotModel
    fun_prop
  unfold coldModel
  simp_rw [cold_thermal]
  fun_prop

theorem models_barrier (ht : 0 < t) (hu : chi t ≤ 1/5)
    (hs : StateEquation hotModel coldModel t) :
    hotModel t < linPbar (chi t) (remainder t) ∧
    coldModel t < linQbar (chi t) (remainder t) :=
  barrier_comparison ht hu models_continuous.1.continuousOn models_continuous.2.continuousOn
    model_initial.1 model_initial.2 hs

#print axioms models_continuous
#print axioms models_barrier

end PlaneAxis

end
end Landau.Sharp
