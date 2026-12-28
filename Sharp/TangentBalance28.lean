module
public import Sharp.TangentCancel28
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

theorem spin_cancel (hq : 0 < q) (j : Fin (q+1)) (v : Space (q+1)) (s t : ℝ)
    (w : Records (q+1)) :
    -Real.sqrt (2/q)*(∑ i, dot (angular j (j.succAbove i)) (brownStep E.brown s t w) *
      (horizontal q (v j)*D E j (v j) s w i+side j v i)) +
      ((∑ i, primitive q (v j) (side j v i) (D E j (v j) t w i)) -
       ∑ i, primitive q (v j) (side j v i) (D E j (v j) s w i)) =
      height q * (∑ i, (offset j v i + Real.sqrt 2 * D E j (v j) s w i) *
        (F E j (v j) t w (some i) - F E j (v j) s w (some i))) +
        v j/q * r2 (D E j (v j) t w - D E j (v j) s w) := by
  simp only [r2,Pi.sub_apply,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc (-Real.sqrt _)]
  exact projected_cancel E hq j v s t w i

theorem cart_scale (hq : 0 < q) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (j : Fin (q+1)) (a t : ℝ) (w : Records (q+1)) :
    Real.sqrt (2*axial q c s) * brownStep E.brown s t w (.inl j) =
      height q * (Real.sqrt (q*c/base q + 4*q*s) *
        (F E j a t w none-F E j a s w none)) := by
  rw [F_none,← mix_cart hq hc hs,← mul_assoc,mul_div_cancel₀ _ (height_pos hq).ne']

theorem step_balance (hq : 0 < q) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (j : Fin (q+1)) (v : Space (q+1)) (t : ℝ) (w : Records (q+1))
    (he : side j (proc E j c v s w) = horizontal q (v j) • D E j (v j) s w) :
    localStep E j c v s t w j +
      (adjust j v t (D E j (v j) t w) - adjust j v s (D E j (v j) s w)) =
      height q * one c (offset j v) s (D E j (v j) s w) (F E j (v j) s w) (F E j (v j) t w) +
      v j/q * (r2 (D E j (v j) t w - D E j (v j) s w) - q*(t-s)) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have ha : v j / (q:ℝ) * (q*(t-s)) = v j*(t-s) := by field_simp
  rw [hot_step,cart_scale E hq hc hs j (v j),one_eq,adjust,adjust,
    mul_add (height q),mul_sub (v j / (q:ℝ)),ha]
  simp only [he,Pi.smul_apply,smul_eq_mul]
  linarith only [spin_cancel E hq j v s t w]

end Tangent

end
end Landau.Sharp
