module
public import Sharp.TangentStrict28
public import Sharp.TangentEntropy28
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


theorem strict_order (hd : 2 ≤ d) [NeZero d] : Moving.StrictOrder d := by
  cases d with
  | zero => omega
  | succ q =>
    have hq : 0 < q := by omega
    obtain ⟨E,he,_,_⟩ := universal_realization hd
    exact strict_of_formula hq (traceB_standard E he hq 0 0)
      (traceB_indep E he 0 0) (formula E he hq)

theorem strict_increment (hd : 2 ≤ d) [NeZero d]
    (j : Fin d) (hc : 0 < c) (hθ : θ ∈ Ioo (0:ℝ) 1) (v : Space d) :
    Moving.increment j c θ v < 0 := by
  obtain ⟨β,hβ,h⟩ := strict_order hd j c hc (r2 v)
  exact (h θ hθ v le_rfl).trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ)
    (sub_pos.mpr hθ.2))

#print axioms strict_order

end Tangent

end
end Landau.Sharp
