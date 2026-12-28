module
public import Sharp.TagHeatField
public import Sharp.TagBandSupport
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

variable [NeZero d] {δ C : ℝ} {φ : Space d → ℝ}

theorem tag_branch_pair (hd : 2 ≤ d) (hs : Standard μ) (hδ : MinDiffusion μ δ)
    (z₀ : Space d) (ht : 0 < t) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    pairing (tagHeatBranch μ δ z₀ t) φ =
      ∫ z, gauss 1 z * pairing (tagResidualCurve μ δ z₀ t)
        (fun x => φ (x+Real.sqrt (bandClock d δ t) • z)) := by
  have hR : LinearLaw (tagResidual μ δ) (tagResidualCurve μ δ z₀) :=
    tagResidualSystem_linear_solution hs hd hδ.1 hδ.2.2 z₀
  have := hR.prob t ht.le
  rw [tagHeatBranch_positive μ δ z₀ ht]
  exact tag_gauss_function (bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht) hφ hc

theorem tag_branch_rate (hd : 2 ≤ d) (hs : Standard μ) (hδ : MinDiffusion μ δ)
    (z₀ : Space d) (ht : 0 < t) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hF : ∀ x z, |tag_heat_field (tagResidual μ δ t) (Real.sqrt (bandClock d δ t))
      (tag_heat_speed d δ t) φ x z| ≤ C*(1+r2 z)) :
    (∫ z, gauss 1 z * pairing (tagResidualCurve μ δ z₀ t) (fun x =>
      tag_heat_field (tagResidual μ δ t) (Real.sqrt (bandClock d δ t))
        (tag_heat_speed d δ t) φ x z)) =
      pairing (tagHeatBranch μ δ z₀ t) (Landau.Velocity.backward (prescribed μ t) φ) := by
  have hR : LinearLaw (tagResidual μ δ) (tagResidualCurve μ δ z₀) :=
    tagResidualSystem_linear_solution hs hd hδ.1 hδ.2.2 z₀
  have := hR.prob t ht.le
  have hb := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  rw [tagHeatBranch_positive μ δ z₀ ht]
  exact tag_heat_fubini hb (smooth_backward _ hφ).continuous (compact_backward _ hc)
    (tag_field_cont hd hφ _ _ _) hF (tag_heat_average hd μ δ t hb hφ hc)

theorem tag_branch_test (hd : 2 ≤ d) (hs : Standard μ) (hδ : MinDiffusion μ δ)
    (z₀ : Space d) (ht : 0 < t) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hF : ∀ x z, |tag_heat_field (tagResidual μ δ t) (Real.sqrt (bandClock d δ t))
      (tag_heat_speed d δ t) φ x z| ≤ C*(1+r2 z))
    (ho : HasDerivAt (fun s => ∫ z, gauss 1 z * pairing (tagResidualCurve μ δ z₀ s)
      (fun x => φ (x+Real.sqrt (bandClock d δ s) • z)))
      (∫ z, gauss 1 z * pairing (tagResidualCurve μ δ z₀ t) (fun x =>
        tag_heat_field (tagResidual μ δ t) (Real.sqrt (bandClock d δ t))
          (tag_heat_speed d δ t) φ x z)) t) :
    HasDerivAt (fun s => pairing (tagHeatBranch μ δ z₀ s) φ)
      (pairing (tagHeatBranch μ δ z₀ t) (Landau.Velocity.backward (prescribed μ t) φ)) t := by
  rw [tag_branch_rate hd hs hδ z₀ ht hφ hc hF] at ho
  refine ho.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs'
  exact tag_branch_pair hd hs hδ z₀ hs' hφ.continuous hc

#print axioms tag_branch_rate
#print axioms tag_branch_test

end
end Landau.Sharp
