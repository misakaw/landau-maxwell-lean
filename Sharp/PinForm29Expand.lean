module
public import Sharp.VectorTransform
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace PinForm
variable {d : ℕ}

open ProbabilityTheory
open scoped NNReal Matrix BigOperators
variable {Ω : Type*} {q : ℕ}
  {B : Fin q → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {o : Ω}
  {z u w : Space q} {a b c t : ℝ}

def meanPin (X : ℝ≥0 → Ω → ℝ) (o : Ω) :=
  ∫ t in (0:ℝ)..1, (1-t) * realPin X t o

theorem cost (a b : ℝ) :
    (∫ t in (0:ℝ)..1, a^2 + (2*a*b-2*a^2)*t + (a^2-2*a*b)*t^2) = (a^2+a*b)/3 := by
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,
    integral_pow,smul_eq_mul]
  · norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem expand (hx : Continuous (fun t => realPin X t o)) (a b : ℝ) :
    pinEnergy (realPin X) a (b-a) o =
      pinEnergy (realPin X) 0 b o + (a^2+a*b)/3 + 2*Real.sqrt 2*a*meanPin X o := by
  rw [← cost a b,meanPin,← intervalIntegral.integral_const_mul]
  unfold pinEnergy
  rw [← intervalIntegral.integral_add,← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    unfold shiftedPin
    ring
  all_goals apply Continuous.intervalIntegrable; try unfold shiftedPin
  all_goals fun_prop

theorem linear (hx : Continuous (fun t => realPin X t o)) :
    evalStats (-1) (bridgeStats X 1 o) - (bridgeStats X 0 o).1 - 1/3 =
      2*Real.sqrt 2*meanPin X o := by
  rw [eval_bridgeStats hx]
  have h := expand hx 1 0
  rw [zero_sub] at h
  change pinEnergy (realPin X) 1 (-1) o - pinEnergy (realPin X) 0 0 o - _ = _
  linarith only [h]

#print axioms expand
#print axioms linear

end PinForm
end
end Landau.Sharp
