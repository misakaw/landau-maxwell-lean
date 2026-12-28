module
public import Sharp.TangentLeft28
public import Sharp.TangentConvergence28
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

theorem side_law (he : E.ContinuousPaths) (hq : 0 < q) (j : Fin (q+1))
    (c : ℝ) (v : Space (q+1)) (ht : 0 ≤ t) :
    ∀ᵐ w ∂E.P, side j (proc E j c v t w) =
      horizontal q (v j) • D E j (v j) t w := by
  simp only [funext_iff]
  refine ae_all_iff.mpr ?_
  intro i
  have hlim := left_limit E he j c v ht (π := scaledTick t)
    (fun _ hr => scaled_partition ht hr)
  apply MeanSquare.constant
  refine meanSquare_of_coord (i := j.succAbove i) hlim ?_ (fun _ => ?_) ?_
  · exact (measurable_pi_apply _).comp (proc_meas E j c v t)
  · exact measurable_const.mul ((measurable_pi_apply i).comp (D_meas E j (v j) t))
  intro n
  filter_upwards [D_zero E j (v j)] with w hw
  rw [cold_sum E hq]
  simp [scaledTick,side,hw]

theorem grid_side (he : E.ContinuousPaths) (hq : 0 < q) (j : Fin (q+1))
    (c : ℝ) (v : Space (q+1)) :
    ∀ᵐ w ∂E.P, ∀ n k : ℕ, side j (proc E j c v (tick n k) w) =
      horizontal q (v j) • D E j (v j) (tick n k) w :=
  ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => side_law E he hq j c v (tick_nonneg n k)

theorem hot_meas (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (s t : ℝ) :
    Measurable (fun w => localStep E j c v s t w j) := by
  simp only [hot_step,dot,brownStep]
  have hb := E.brown_meas
  fun_prop

theorem hot_limit (he : E.ContinuousPaths) (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) :
    MeanSquare E.P (fun n w => left E j c v (tick n) (n+1) w j)
      (fun w => proc E j c v 1 w j) := by
  refine meanSquare_of_coord (i := j)
    (left_limit E he j c v zero_le_one (π := tick) (fun _ hr => tick_partition hr))
    ((measurable_pi_apply j).comp (proc_meas E j c v 1)) ?_ (fun _ => ae_of_all _ (fun _ => rfl))
  intro n
  simp only [left_eq,Finset.sum_apply]
  exact Finset.measurable_fun_sum _ (fun _ _ => hot_meas E j c v _ _)

end Tangent

end
end Landau.Sharp
