module

public import Landau.LinearMoments
public import Landau.MeasureUniqueness
public import Landau.WalkLaw

@[expose] public section

/-! The limit of the finite-noise walks is the unique nonlinear solution.
The conclusion quantifies over all weak competitors, even when the initial
law has no density. Its covariances need not be postulated at positive times. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

def WellPosed (μ : Measure (Space d)) : Prop :=
  ∃ ν : Curve d, Weak ν ∧ ν 0 = μ ∧ ∀ ξ, Weak ξ → ξ 0 = μ → EqOn ν ξ (Ici 0)

theorem Walk.solution [NeZero d] [IsProbabilityMeasure μ] (hs : Standard μ)
    (hd : 2 ≤ d) {H : ℝ} (hh : 0 < H) : MomentFlow (evolution μ H) := by
  apply LinearMoments.momentFlow
  · rw [evolution_zero]
    exact linear_solution hs hd hh
  rw [evolution_zero]
  exact hs

theorem Standard.existence (hs : Standard μ) (hd : 2 ≤ d) :
    ∃ ν : Curve d, MomentFlow ν ∧ ν 0 = μ := by
  let _ := hs.prob
  have : NeZero d := ⟨by omega⟩
  exact ⟨_,Walk.solution hs hd zero_lt_one,Walk.evolution_zero _⟩

theorem Standard.unique (hs : Standard μ) (h : Weak ν) (k : Weak ξ)
    (he : ν 0 = μ) (hf : ξ 0 = μ) : EqOn ν ξ (Ici 0) := by
  have hv := h.momentFlow (he.symm ▸ hs)
  have hw := k.momentFlow (hf.symm ▸ hs)
  exact fun _ ht => hv.unique hw (he.trans hf.symm) ht

theorem Standard.wellPosed (hs : Standard μ) (hd : 2 ≤ d) : WellPosed μ := by
  obtain ⟨ν,h,he⟩ := hs.existence hd
  exact ⟨ν,h.toNormalizedWeak.toWeak,he,fun _ k hf =>
    hs.unique h.toNormalizedWeak.toWeak k he hf⟩

end
end Landau.Velocity
