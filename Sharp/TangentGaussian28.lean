module
public import Sharp.TangentTicks28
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

theorem tick_inc_law (h : IsBrownianReal B P) (n k : ℕ) :
    HasLaw (fun w => B (tick n (k+1)).toNNReal w - B (tick n k).toNNReal w)
      (gaussianReal 0 (delta n).toNNReal) P := by
  have he := h.hasLaw_sub (tick n (k+1)).toNNReal (tick n k).toNNReal
  have hd : nnDist ((tick n (k+1)).toNNReal:ℝ) ((tick n k).toNNReal:ℝ) =
      (delta n).toNNReal := by
    apply NNReal.eq
    rw [coe_nnDist,Real.dist_eq,Real.coe_toNNReal _ (tick_nonneg _ _),
      Real.coe_toNNReal _ (tick_nonneg _ _),tick_gap,abs_of_pos (delta_pos n),
      Real.coe_toNNReal _ (delta_pos n).le]
  rw [← hd]
  exact he

theorem tick_indep (h : IsBrownianReal B P) (n : ℕ) :
    iIndepFun (fun k : Fin (n+1) => fun w =>
      B (tick n (k.val+1)).toNNReal w - B (tick n k.val).toNNReal w) P :=
  h.hasIndepIncrements (n+1) (fun k => (tick n k.val).toNNReal)
    (fun _ _ hk => Real.toNNReal_mono (tick_mono n hk))

end Tangent

end
end Landau.Sharp
