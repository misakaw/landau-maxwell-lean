module
public import Sharp.TangentGaussian28
public import Sharp.TangentNormalSum28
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


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}

def line (n : ℕ) (b : ℕ → ℝ) (x : ℝ≥0 → ℝ) :=
  ∑ k ∈ Finset.range (n+1), b k * (x (tick n (k+1)).toNNReal - x (tick n k).toNNReal)

def lineVar (n : ℕ) (b : ℕ → ℝ) :=
  ∑ k : Fin (n+1), NNReal.mk (b k.val ^ 2) (sq_nonneg _) * (delta n).toNNReal

@[fun_prop] theorem line_meas (n : ℕ) (b : ℕ → ℝ) : Measurable (line n b) := by
  unfold line
  fun_prop

theorem lineVar_val (n : ℕ) (b : ℕ → ℝ) :
    (lineVar n b:ℝ) = ∑ k ∈ Finset.range (n+1), delta n * (b k)^2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => delta n * (b k)^2)]
  simp only [lineVar,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_mk,
    Real.coe_toNNReal _ (delta_pos n).le,mul_comm]

theorem line_law (h : IsBrownianReal B P) (n : ℕ) (b : ℕ → ℝ) :
    HasLaw (fun w => line n b (fun t => B t w)) (gaussianReal 0 (lineVar n b)) P := by
  let σ (k : Fin (n+1)) := NNReal.mk (b k.val ^ 2) (sq_nonneg _) * (delta n).toNNReal
  let X (k : Fin (n+1)) (w : Ω) :=
    b k.val * (B (tick n (k.val+1)).toNNReal w - B (tick n k.val).toNNReal w)
  have hi : iIndepFun X P :=
    (tick_indep h n).comp (fun k x => b k.val*x) (fun _ => measurable_const.mul measurable_id)
  have hg (k : Fin (n+1)) : HasLaw (X k) (gaussianReal 0 (σ k)) P := by
    have he := gaussianReal_const_mul (tick_inc_law h n k.val) (b k.val)
    rw [mul_zero] at he
    exact he
  have he : (fun w => line n b (fun t => B t w)) = (fun w => ∑ k, X k w) := by
    funext w
    unfold line
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      b k * (B (tick n (k+1)).toNNReal w - B (tick n k).toNNReal w))]
  rw [he]
  exact normal_sum hi hg Finset.univ

end Tangent

end
end Landau.Sharp
