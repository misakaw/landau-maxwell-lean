module
public import Sharp.TangentFunctional28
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

theorem sum_normal {X : ι → Ω → ℝ} {σ : ι → ℝ≥0}
    (h : iIndepFun X P) (hg : ∀ i, HasLaw (X i) (gaussianReal 0 (σ i)) P) (s : Finset ι) :
    HasLaw (∑ i ∈ s, X i) (gaussianReal 0 (∑ i ∈ s, σ i)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,gaussianReal_zero_var]
    exact ⟨aemeasurable_const,by simp [show (0 : Ω → ℝ) = (fun _ => 0) from rfl]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have hh := (h.indepFun_finsetSum_of_notMem₀ (fun k => (hg k).aemeasurable) hi).symm
    refine ⟨(hg i).aemeasurable.add ih.aemeasurable,?_⟩
    simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun hh (hg i) ih

theorem normal_sum {X : ι → Ω → ℝ} {σ : ι → ℝ≥0}
    (h : iIndepFun X P) (hg : ∀ i, HasLaw (X i) (gaussianReal 0 (σ i)) P) (s : Finset ι) :
    HasLaw (fun w => ∑ i ∈ s, X i w) (gaussianReal 0 (∑ i ∈ s, σ i)) P := by
  simpa only [show (fun w => ∑ i ∈ s, X i w) = (∑ i ∈ s, X i) by
    funext w; rw [Finset.sum_apply] ] using sum_normal h hg s

omit [IsProbabilityMeasure P] in
theorem unit_normal_scale {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P)
    {v : ℝ} (hv : 0 ≤ v) :
    HasLaw (fun w => X w * Real.sqrt v) (gaussianReal 0 v.toNNReal) P := by
  have hh := gaussianReal_mul_const h (Real.sqrt v)
  have he : NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) = v.toNNReal :=
    NNReal.eq ((Real.sq_sqrt hv).trans (Real.coe_toNNReal _ hv).symm)
  rwa [mul_zero,mul_one,he] at hh

end Tangent

end
end Landau.Sharp
