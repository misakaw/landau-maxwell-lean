module
public import Sharp.TangentGrid28
public import Sharp.TangentTransfer28
public import Sharp.TangentSplit28
public import Sharp.TangentIndep28
public import Sharp.TangentFinite28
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

theorem independent (he : E.ContinuousPaths) (j : Fin (q+1)) (a : ℝ) : Independent E j a :=
  projections_independent E he (rotate j a) (rotate_orthogonal j a)

def traceB (j : Fin (q+1)) (a : ℝ) (i : Fin q) (t : ℝ≥0) (w : Records (q+1)) :=
  transverse E j a w i t

theorem traceB_standard (he : E.ContinuousPaths) (hq : 0 < q)
    (j : Fin (q+1)) (a : ℝ) (i : Fin q) :
    IsBrownianReal (traceB E j a i) E.P :=
  signal_standard E hq he j a (.inl i)

theorem traceB_indep (he : E.ContinuousPaths) (j : Fin (q+1)) (a : ℝ) :
    iIndepFun (fun i w t => traceB E j a i t w) E.P :=
  transverse_indep E (independent E he j a)

def error (j : Fin (q+1)) (a : ℝ) (n : ℕ) (w : Records (q+1)) :=
  ∑ k ∈ Finset.range (n+1), (r2 (D E j a (tick n (k+1)) w -
    D E j a (tick n k) w) - q * delta n)

theorem end_limit (he : E.ContinuousPaths) (hq : 0 < q) (hc : 0 ≤ c)
    (j : Fin (q+1)) (v : Space (q+1))
    (hQ : TendstoInMeasure E.P (error E j (v j)) atTop (fun _ => (0:ℝ))) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ᵐ w ∂E.P,
      Tendsto (fun n => discrete c (offset j v) (u n)
        (transverse E j (v j)) (auxiliary E j (v j)) w)
        atTop (𝓝 (normalize j v 1 (proc E j c v 1 w))) := by
  obtain ⟨u,hu,h⟩ := common_subsequence (hot_limit E he j c v).in_measure hQ
  refine ⟨u,hu,?_⟩
  filter_upwards [h,grid_balance E he hq hc j v,normalize_position E he hq j c v] with w hw hb hp
  rw [hp]
  let y := adjust j v 1 (D E j (v j) 1 w)
  have ha : Tendsto (fun n => (left E j c v (tick (u n)) (u n+1) w j + y -
        v j/q * error E j (v j) (u n) w)/height q)
      atTop (𝓝 ((proc E j c v 1 w j + y) / height q)) := by
    simpa only [mul_zero,sub_zero] using
      (((hw.1.add_const y).sub (hw.2.const_mul (v j/q))).div_const (height q))
  have hl : Tendsto (fun n => approx E j c v (u n) w)
      atTop (𝓝 ((proc E j c v 1 w j + y) / height q)) := by
    refine ha.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [y,error]
    rw [hb (u n),add_sub_cancel_right,mul_div_cancel_left₀ _ (height_pos hq).ne']
  exact tendsto_const_nhds.prodMk_nhds hl

end Tangent

end
end Landau.Sharp
