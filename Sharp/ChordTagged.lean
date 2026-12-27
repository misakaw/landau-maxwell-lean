module
public import Sharp.ChordKernel
public import Sharp.TagThreshold
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom

variable {ι : Type*} [Fintype ι] {A : Cloud ι d} {δ β : ℝ}

/-- The directional reciprocal chord can be applied before averaging over
the initial atom. There is no cost for the displacement of the conditional mean. -/
theorem chord_tag_price [NeZero d] (hv : MomentFlow ν) (h₀ : ν 0 = A.start)
    (hs : Standard A.start) (hδ : MinDiffusion A.start δ)
    (hβ : δ < β) (htop : β ≤ 2) (hm : ∀ i, diffusivity A.start i ≤ β)
    (he : ∀ k, branchDerivative (prescribed A.start) (tagHeatBranch A.start δ (A.z k)))
    (ht : 0 < t) :
    dissipationAt ν t ≤ clockPrice hv.dim hs t (chordInfo A.start δ β t)
      (clockProjection A.start t) := by
  obtain ⟨E,_,_,_⟩ := universal_realization hv.dim
  have hl := tag_logs_of_deriv hv.dim hs hδ he ht
  exact tag_price E hv h₀ hs ht hl (fun i => tag_info_bound fun k =>
    chord_tag_info hv.dim hs hδ hβ htop hm ht k i (tag_prepared hv.dim hs hδ ht k).1
      (hl k).2) (clockProjection A.start t)

theorem chord_finite_of_deriv [NeZero d] (hv : MomentFlow ν) (h₀ : ν 0 = μ)
    (hs : Standard μ) (ha : FewAtoms μ) (hδ : MinDiffusion μ δ)
    (hβ : δ < β) (htop : β ≤ 2) (hm : ∀ i, diffusivity μ i ≤ β)
    (he : ∀ z, branchDerivative (prescribed μ) (tagHeatBranch μ δ z))
    (ht : 0 < t) :
    dissipationAt ν t ≤ clockPrice hv.dim hs t (chordInfo μ δ β t)
      (clockProjection μ t) := by
  obtain ⟨_,_,A,rfl⟩ := ha.cloud hs.prob
  exact chord_tag_price hv h₀ hs hδ hβ htop hm (fun k => he (A.z k)) ht

#print axioms chord_tag_price
#print axioms chord_finite_of_deriv

end
end Landau.Sharp
