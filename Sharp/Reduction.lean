module
public import Sharp.Budget
public import Sharp.Weighted
public import Sharp.Reweight
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

theorem local_weights (d : ℕ) : LocalWeights d := by
  intro ρ hρ
  have := hρ.prob
  have hw : WeightApproxHyp ρ := by
    intro E _ _ _ F hF
    let A (k : ℕ) := Metric.closedBall (0 : Space d) (k:ℝ)
    have hA (k) : MeasurableSet (A k) := Metric.isClosed_closedBall.measurableSet
    have hmono (i j : ℕ) (hij : i ≤ j) : A i ⊆ A j :=
      Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij)
    have hcover (x : Space d) : ∃ k, x ∈ A k := by
      obtain ⟨k,hk⟩ := exists_nat_ge ‖x‖
      exact ⟨k,Metric.mem_closedBall.mpr (by rwa [dist_zero_right])⟩
    obtain ⟨w,hw,hb,hk,he,hl⟩ := exists_compactly_supported_reweights hF hA hmono hcover
    exact ⟨w,fun n => ⟨hw n,hb n,hk n,he n⟩,hl⟩
  obtain ⟨w,h₁,h₂⟩ := bounded_standard hρ hw
  refine ⟨w,?_,h₂⟩
  intro n
  obtain ⟨hm,hb,⟨k,hk⟩,hs,he⟩ := h₁ n
  exact ⟨hm,hb,⟨k,fun x hx => hk x (by simpa [Metric.mem_closedBall] using hx)⟩,hs,he⟩

/-- A violation by any standard flow persists at the very same time with
bounded initial support and exactly the same prescribed diffusion. -/
theorem bounded_violation [NeZero d] (hd : 2 ≤ d) (E : Experiment d)
    (hv : MomentFlow ν) (ht : 0 < t) {C : ℝ} (hC : 0 ≤ C)
    (h : C < ScaledD ν t) :
    ∃ ρ : Measure (Space d), Standard ρ ∧ BoundedStart ρ ∧
      diffusivity ρ = diffusivity (ν 0) ∧ C < ScaledD (E.pathLaw ρ) t := by
  by_contra! hh
  exact h.not_ge (bounded_transfer hd (local_weights d) E hv ht hC hh)

/-- The exact reduction of the published constant to bounded-start
random score estimates on one universal stochastic realization. -/
theorem bounded_scores_iff [NeZero d] (hd : 2 ≤ d) (E : Experiment d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔ BoundedScores E :=
  (realization_iff hd (local_weights d) E).trans (experiment_iff_scores hd E)

theorem physical_reduction (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ E : Experiment d, E.ContinuousPaths ∧ StandardDrivers E.P E.information E.brown ∧
      (∀ μ : Measure (Space d), Standard μ → MaxwellRealization E μ) ∧
      (Twin.bestConstant d = (d:ℝ)+1 ↔ BoundedScores E) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E,hc,hb,hs⟩ := universal_realization hd
  exact ⟨E,hc,hb,hs,bounded_scores_iff hd E⟩

#print axioms local_weights
#print axioms bounded_violation
#print axioms bounded_scores_iff
#print axioms physical_reduction
end
end Landau.Sharp
