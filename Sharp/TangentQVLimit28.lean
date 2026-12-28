module
public import Sharp.TangentQV28
public import Sharp.TangentIdentify28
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


variable (E : Experiment (q+1))

theorem error_L2 (he : E.ContinuousPaths) (hq : 0 < q) (j : Fin (q+1)) (a : ℝ) (n : ℕ) :
    MemLp (error E j a n) 2 E.P := by
  simp only [show error E j a n = (fun w => ∑ i, deviation (traceB E j a i) n w)
    from funext (error_eq E j a n)]
  exact memLp_finsetSum _ fun i _ => deviation_L2 (traceB_standard E he hq j a i) n

theorem error_sq (he : E.ContinuousPaths) (hq : 0 < q) (j : Fin (q+1)) (a : ℝ) (n : ℕ) :
    (∫ w, error E j a n w ^ 2 ∂E.P) ≤ q * (q * (delta n * fourthCost)) := by
  let X (i : Fin q) := deviation (traceB E j a i) n
  have hi (i : Fin q) : Integrable (fun w => X i w^2) E.P :=
    (deviation_L2 (traceB_standard E he hq j a i) n).integrable_sq
  have hs := integrable_finsetSum Finset.univ (fun i _ => hi i)
  refine (integral_mono ((error_L2 E he hq j a n).integrable_sq) (hs.const_mul (q:ℝ))
    (fun w => ?_)).trans_eq ?_
  · rw [error_eq]
    simpa [X] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin q => (1:ℝ))
      (fun i => X i w)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  have hX (i : Fin q) : (∫ w, X i w ^ 2 ∂E.P) = delta n * fourthCost :=
    deviation_sq (traceB_standard E he hq j a i) n
  simp [hX]

theorem error_limit (he : E.ContinuousPaths) (hq : 0 < q) (j : Fin (q+1)) (a : ℝ) :
    TendstoInMeasure E.P (error E j a) atTop (fun _ => (0:ℝ)) := by
  apply MeanSquare.in_measure
  have h : Tendsto (fun n => (q:ℝ)*(q*(delta n * fourthCost))) atTop (𝓝 0) := by
    simpa using ((delta_limit.mul_const fourthCost).const_mul (q:ℝ)).const_mul (q:ℝ)
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  simp only [zero_sub,neg_sq]
  exact ⟨(error_L2 E he hq j a n).integrable_sq,(error_sq E he hq j a n).trans_lt hn⟩

/-- The actual terminal law of the limiting stochastic equation,
identified for every starting vector on a single Brownian space. -/
theorem identified (he : E.ContinuousPaths) (hq : 0 < q) : Identified E.P (traceB E 0 0) :=
  identified_of_variation E he hq (error_limit E he hq)

#print axioms identified

end Tangent

end
end Landau.Sharp
