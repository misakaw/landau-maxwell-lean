module
public import Sharp.TangentLine28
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


variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] {W : Ω → Traces ι}

theorem weighted_sum (n : ℕ) (b : ℕ → ι → ℝ) (W : Traces ι) :
    weighted n b W = ∑ i, line n (fun k => b k i) (W i) := by
  rw [weighted,Finset.sum_comm]
  rfl

theorem variance_sum (n : ℕ) (b : ℕ → ι → ℝ) :
    (variance n b).toNNReal = ∑ i, lineVar n (fun k => b k i) := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (variance_nn n b),NNReal.coe_sum]
  simp only [lineVar_val,variance,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem weighted_law
    (h : ∀ i, IsBrownianReal (fun t w => W w i t) P)
    (hi : iIndepFun (fun i w => W w i) P)
    (n : ℕ) (b : ℕ → ι → ℝ) :
    HasLaw (fun w => weighted n b (W w)) (gaussianReal 0 (variance n b).toNNReal) P := by
  have hh := hi.comp (fun i => line n (fun k => b k i)) (fun i => line_meas _ _)
  simp only [weighted_sum,variance_sum]
  exact normal_sum hh (fun i => line_law (h i) n (fun k => b k i)) _

theorem weighted_map
    (h : ∀ i, IsBrownianReal (fun t w => W w i t) P)
    (hi : iIndepFun (fun i w => W w i) P)
    (n : ℕ) (b : ℕ → ι → ℝ) :
    P.map (fun w => weighted n b (W w)) =
      (gaussianReal 0 1).map (fun x => x * Real.sqrt (variance n b)) := by
  have h1 : HasLaw (fun x => x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id,Measure.map_id⟩
  exact (weighted_law h hi n b).map_eq.trans
    (unit_normal_scale h1 (variance_nn n b)).map_eq.symm

end Tangent

end
end Landau.Sharp
