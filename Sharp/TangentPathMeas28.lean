module
public import Sharp.TangentWeighted28
public import Sharp.TangentVariance28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


@[fun_prop] theorem point_meas {ι : Type} (t : ℝ) :
    Measurable (fun x : Traces ι => point x t) :=
  Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply i)

@[fun_prop] theorem beta_meas (c : ℝ) (z : Space q) (s : ℝ) (i : Option (Fin q)) :
    Measurable (fun x => beta c z s x i) := by
  cases i <;> simp only [beta] <;> fun_prop

@[fun_prop] theorem endpoint_meas (q : ℕ) : Measurable (endpoint (q := q)) := by
  unfold endpoint
  fun_prop

@[fun_prop] theorem coeffs_meas (c : ℝ) (z : Space q) (n k : ℕ) (i : Option (Fin q)) :
    Measurable (fun Y => coeffs c z n Y k i) :=
  (beta_meas _ _ _ _).comp (point_meas _)

@[fun_prop] theorem functional_meas (c : ℝ) (z : Space q) (n : ℕ) :
    Measurable (fun p : Traces (Fin q) × Traces (Option (Fin q)) =>
      functional c z n p.1 p.2) := by
  unfold functional weighted
  apply Finset.measurable_fun_sum
  intro k _
  apply Finset.measurable_fun_sum
  intro i _
  exact ((coeffs_meas c z n k i).comp measurable_fst).mul
    ((((measurable_pi_apply i).comp (point_meas (tick n (k+1)))).comp measurable_snd).sub
      (((measurable_pi_apply i).comp (point_meas (tick n k))).comp measurable_snd))

@[fun_prop] theorem V_meas (c : ℝ) (z : Space q) (n : ℕ) :
    Measurable (V c z n) := by
  unfold V variance
  fun_prop

def normalSignal (c : ℝ) (z : Space q) (n : ℕ) (p : Traces (Fin q) × ℝ) :=
  p.2 * Real.sqrt (V c z n p.1)

@[fun_prop] theorem normalSignal_meas (c : ℝ) (z : Space q) (n : ℕ) :
    Measurable (normalSignal c z n) := by unfold normalSignal; fun_prop

end Tangent

end
end Landau.Sharp
