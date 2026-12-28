module
public import Sharp.TangentStreams28
public import Sharp.TangentBalance28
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

def approx (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (n : ℕ) (w : Records (q+1)) :=
  functional c (offset j v) n (transverse E j (v j) w) (auxiliary E j (v j) w)

theorem adjust_zero (j : Fin (q+1)) (v : Space (q+1)) :
    adjust j v 0 0 = 0 := by simp [adjust,primitive]

theorem grid_balance (he : E.ContinuousPaths) (hq : 0 < q) (hc : 0 ≤ c)
    (j : Fin (q+1)) (v : Space (q+1)) :
    ∀ᵐ w ∂E.P, ∀ n : ℕ,
      left E j c v (tick n) (n+1) w j + adjust j v 1 (D E j (v j) 1 w) =
        height q * approx E j c v n w + v j/q *
        ∑ k ∈ Finset.range (n+1), (r2 (D E j (v j) (tick n (k+1)) w -
          D E j (v j) (tick n k) w) - q * delta n) := by
  filter_upwards [grid_side E he hq j c v,D_zero E j (v j)] with w hw hz n
  let a (k : ℕ) := adjust j v (tick n k) (D E j (v j) (tick n k) w)
  have ht : (∑ k ∈ Finset.range (n+1), (a (k+1)-a k)) = adjust j v 1 (D E j (v j) 1 w) := by
    rw [Finset.sum_range_sub a]
    simp only [a,tick_zero,tick_end,hz,adjust_zero,sub_zero]
  rw [left_eq,Finset.sum_apply,← ht,← Finset.sum_add_distrib,approx,functional_streams,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := step_balance E hq hc (tick_nonneg n k) j v (tick n (k+1)) w (hw n k)
  rw [tick_gap] at h
  exact h

end Tangent

end
end Landau.Sharp
