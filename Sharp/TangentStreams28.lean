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

def transverse (j : Fin (q+1)) (a : ℝ) (w : Records (q+1)) : Traces (Fin q) :=
  fun i t => D E j a t w i

def auxiliary (j : Fin (q+1)) (a : ℝ) (w : Records (q+1)) : Traces (Option (Fin q)) :=
  fun i t => F E j a t w i

@[fun_prop] theorem transverse_meas (j : Fin (q+1)) (a : ℝ) :
    Measurable (transverse E j a) := Measurable.of_eval fun i => Measurable.of_eval fun t =>
  signal_meas E j a (.inl i) t

@[fun_prop] theorem auxiliary_meas (j : Fin (q+1)) (a : ℝ) :
    Measurable (auxiliary E j a) := Measurable.of_eval fun i => Measurable.of_eval fun t =>
  signal_meas E j a (.inr i) t

theorem point_transverse (j : Fin (q+1)) (a : ℝ) (w : Records (q+1)) (hs : 0 ≤ s) :
    point (transverse E j a w) s = D E j a s w := by
  funext i
  simp only [point,transverse,Real.coe_toNNReal _ hs]

theorem point_auxiliary (j : Fin (q+1)) (a : ℝ) (w : Records (q+1)) (hs : 0 ≤ s) :
    point (auxiliary E j a w) s = F E j a s w := by
  funext i
  simp only [point,auxiliary,Real.coe_toNNReal _ hs]

theorem functional_streams (c : ℝ) (j : Fin (q+1)) (v : Space (q+1)) (n : ℕ)
    (w : Records (q+1)) :
    functional c (offset j v) n (transverse E j (v j) w) (auxiliary E j (v j) w) =
    ∑ k ∈ Finset.range (n+1), one c (offset j v) (tick n k) (D E j (v j) (tick n k) w)
      (F E j (v j) (tick n k) w) (F E j (v j) (tick n (k+1)) w) := by
  simp only [functional_eq,point_transverse E _ _ _ (tick_nonneg _ _),
    point_auxiliary E _ _ _ (tick_nonneg _ _)]

theorem normalize_position (he : E.ContinuousPaths) (hq : 0 < q) (j : Fin (q+1))
    (c : ℝ) (v : Space (q+1)) :
    ∀ᵐ w ∂E.P, normalize j v 1 (proc E j c v 1 w) =
      (endpoint (transverse E j (v j) w),
        (proc E j c v 1 w j + adjust j v 1 (D E j (v j) 1 w)) / height q) := by
  filter_upwards [side_law E he hq j c v zero_le_one] with w hw
  simp only [normalize,hw,correction_scaled,Prod.mk.injEq,and_true]
  funext i
  have := width_pos hq (v j)
  simp only [Pi.smul_apply,smul_eq_mul,horizontal,endpoint,transverse,NNReal.coe_one]
  field_simp

end Tangent

end
end Landau.Sharp
