module

public import Landau.Weak

@[expose] public section

/-! Centered measures of prescribed energy, in any coordinate frame. -/
namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

/-- Section 11 normalization, with no diagonal covariance assumption. -/
structure Normalized (μ : Measure (Space d)) : Prop extends SecondMoments μ where
  prob : IsProbabilityMeasure μ
  centered : ∀ i, firstMoment μ i = 0
  energy : (∫ x, r2 x ∂μ) = d

theorem Standard.normalized (h : Standard μ) : Normalized μ :=
  ⟨h.toSecondMoments,h.prob,h.centered,h.total.value⟩

theorem Normalized.mass_one (h : Normalized μ) : mass μ = 1 := by
  let _ := h.prob
  simp [mass]

theorem Normalized.trace (h : Normalized μ) : ∑ i, diagonal μ i = d :=
  h.toSecondMoments.total.value.symm.trans h.energy

end
end Landau.Velocity
