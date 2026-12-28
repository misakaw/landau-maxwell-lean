module
public import Sharp.ChordPriceTransfer28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

variable {δ β : ℝ}

/-- The derivative identity concerns only the explicit auxiliary branches.
No moment beyond the second is imposed on the input in this transfer. -/
theorem chord_price_of_branch [NeZero d] (hv : MomentFlow ν) (he : ν 0 = μ)
    (hs : Standard μ) (ht : 0 < t) (hδ : MinDiffusion μ δ)
    (hβ : δ < β) (htop : β ≤ 2) (hu : ∀ i, diffusivity μ i ≤ β)
    (hbr : ∀ ρ : Measure (Space d), Standard ρ → MinDiffusion ρ δ →
      ∀ z, branchDerivative (prescribed ρ) (tagHeatBranch ρ δ z)) :
    dissipationAt ν t ≤ clockPrice hv.dim hs t
      (chordInfo μ δ β t) (clockProjection μ t) := by
  have hd := hv.dim
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  let P := clockPrice hd hs t (chordInfo μ δ β t) (clockProjection μ t)
  have hp : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hc : 0 ≤ (Real.exp (2*t)-1)*P :=
    mul_nonneg hp.le (clock_price_nonneg hd hs ht _)
  by_contra! hh
  have hg : (Real.exp (2*t)-1)*P < ScaledD ν t := mul_lt_mul_of_pos_left hh hp
  obtain ⟨ρ,hr,ha,hm,hv'⟩ := atomic_violation E hd hv ht hc hg
  rw [he] at hm
  have hdiff : diffusivity ρ = diffusivity μ := by
    funext j
    rw [diffusivity,diffusivity,hm]
  have hδ' : MinDiffusion ρ δ := ⟨hδ.1,hδ.2.1,by rw [hdiff];exact hδ.2.2⟩
  have := hr.prob
  obtain ⟨hw,he'⟩ := E.velocity_solution hr hd
  have hb := chord_finite_of_deriv hw he' hr ha hδ' hβ htop
    (by rw [hdiff];exact hu) (hbr ρ hr hδ') ht
  rw [chord_price_transfer hd hs hr ht hm] at hb
  exact hv'.not_ge (mul_le_mul_of_nonneg_left hb hp.le)

#print axioms chord_price_of_branch

end
end Landau.Sharp
