module
public import Sharp.TangentSquares28
public import Sharp.TangentEnd28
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


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem fluct_scale (n : ℕ) (x : ℝ) :
    delta n * fluct (x / Real.sqrt (delta n)) = x^2 - delta n := by
  have := delta_pos n
  rw [fluct,div_pow,Real.sq_sqrt this.le,mul_sub,mul_div_cancel₀ _ this.ne',mul_one]

def deviation (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (w : Ω) := delta n * centeredTotal B n w

omit [MeasurableSpace Ω] in
theorem deviation_eq (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (w : Ω) :
    deviation B n w = ∑ k ∈ Finset.range (n+1),
      ((B (tick n (k+1)).toNNReal w - B (tick n k).toNNReal w)^2 - delta n) := by
  rw [deviation,centeredTotal,Finset.mul_sum,← Fin.sum_univ_eq_sum_range
    (fun k => (B (tick n (k+1)).toNNReal w - B (tick n k).toNNReal w)^2 - delta n)]
  exact Finset.sum_congr rfl fun k _ => fluct_scale _ _

theorem deviation_L2 (h : IsBrownianReal B P) (n : ℕ) :
    MemLp (deviation B n) 2 P := (total_L2 h n).const_mul _

theorem deviation_sq [IsProbabilityMeasure P] (h : IsBrownianReal B P) (n : ℕ) :
    (∫ w, deviation B n w ^ 2 ∂P) = delta n * fourthCost := by
  simp only [deviation,mul_pow]
  rw [integral_const_mul,total_sq h,delta]
  field_simp

variable (E : Experiment (q+1))

theorem error_eq (j : Fin (q+1)) (a : ℝ) (n : ℕ) (w : Records (q+1)) :
    error E j a n w = ∑ i, deviation (traceB E j a i) n w := by
  simp only [deviation_eq,traceB,transverse,Real.coe_toNNReal _ (tick_nonneg _ _)]
  rw [Finset.sum_comm]
  simp [error,r2,Finset.sum_sub_distrib]

end Tangent

end
end Landau.Sharp
