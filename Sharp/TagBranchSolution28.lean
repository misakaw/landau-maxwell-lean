module
public import Sharp.TagHeatBridge28
public import Sharp.TagOuterDerivative28
public import Sharp.ChordPriceLift28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

variable {δ β : ℝ}

/-- The tagged Gaussian branch satisfies the original linear equation
for every starting point, including singular initial covariance. -/
theorem tag_branch_derivative [NeZero d] (hd : 2 ≤ d) (hs : Standard μ)
    (hδ : MinDiffusion μ δ) (z₀ : Space d) :
    branchDerivative (prescribed μ) (tagHeatBranch μ δ z₀) := by
  intro φ hφ hc t ht
  obtain ⟨C,_,hF⟩ := tag_heat_field_bound hd hφ hc (abs_nonneg (tag_heat_speed d δ t))
  exact tag_branch_test hd hs hδ z₀ ht hφ hc
    (hF _ (tag_residual_bound hd hs hδ ht.le) _ _ (tag_width_bound hd hδ.2.1 ht) le_rfl)
    (tag_heat_outer_deriv28 μ δ hs hd hδ z₀ hφ hc ht)

theorem tag_heat_linear [NeZero d] (hd : 2 ≤ d) (hs : Standard μ)
    (hδ : MinDiffusion μ δ) (z₀ : Space d) :
    LinearLaw (prescribed μ) (tagHeatBranch μ δ z₀) :=
  tag_branch_linear hd hs hδ (tag_branch_derivative hd hs hδ z₀)

/-- The projected, atomwise speed estimate transfers to every moment flow
at every positive time. The two bounds are on the known initial diffusivities. -/
theorem chord_price (hv : MomentFlow ν) (he : ν 0 = μ) (hs : Standard μ) (ht : 0 < t)
    (hδ : MinDiffusion μ δ) (hβ : δ < β) (htop : β ≤ 2)
    (hu : ∀ i, diffusivity μ i ≤ β) :
    dissipationAt ν t ≤ clockPrice hv.dim hs t
      (chordInfo μ δ β t) (clockProjection μ t) := by
  have hd := hv.dim
  have : NeZero d := ⟨by omega⟩
  exact chord_price_of_branch hv he hs ht hδ hβ htop hu
    (fun _ hρ hρ' z => tag_branch_derivative hd hρ hρ' z)

theorem chord_price_min (hv : MomentFlow ν) (he : ν 0 = μ) (hs : Standard μ) (ht : 0 < t)
    (hδ : MinDiffusion μ δ) :
    dissipationAt ν t ≤ clockPrice hv.dim hs t
      (chordInfo μ δ ((d:ℝ)/order d) t) (clockProjection μ t) := by
  obtain ⟨hβ,htop,hu⟩ := chord_top hv.dim hs hδ
  exact chord_price hv he hs ht hδ hβ htop hu

theorem Small.dissipation_le_offer (hv : MomentFlow ν) (he : ν 0 = μ) (ht : 0 < t)
    {e : Fin d} (hδ : MinDiffusion μ (diffusivity μ e)) :
    ScaledD ν t ≤ Small.scaledOffer μ e t := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  exact Small.scale_price_le_offer hv.dim hs ht hδ (chord_price_min hv he hs ht hδ)

#print axioms tag_branch_derivative
#print axioms tag_heat_linear
#print axioms chord_price
#print axioms Small.dissipation_le_offer

end
end Landau.Sharp
