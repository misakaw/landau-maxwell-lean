module
public import Sharp.Early28Window
public import Sharp.Response28SeriesLimits
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

open Response28.Limits

/-- All moving-data slopes on all intermediate time scales, including
sequences where the ratio of times tends to zero. -/
theorem expansion : Expansion := by
  intro ρ k τ h σ a u
  constructor
  · have h₁ := hot_sequence_asymptotic ρ τ σ k h.standard h.time u.within h.thin
    have hv := h₁.sub (u.limit.const_mul (13/6:ℝ))
    rw [show (0:ℝ)-13/6*a = -13/6*a by ring] at hv
    apply hv.congr'
    filter_upwards with n
    simp only [Response28.alpha,amp]
    ring
  intro i hi
  have h₁ := cold_sequence_asymptotic ρ τ σ k i hi h.standard h.time u.within h.thin
  have hv := h₁.sub (u.limit.const_mul (7/4:ℝ))
  rw [show (0:ℝ)-7/4*a = -7/4*a by ring] at hv
  apply hv.congr'
  filter_upwards with n
  simp only [Response28.alpha,amp]
  ring

/-- The upper bound four holds on one interval shared by all normalized
weak solutions in three dimensions. -/
theorem short :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve 3, Weak ξ → Normalized (ξ 0) → ScaledD ξ t ≤ 4 :=
  weak_of_expansion expansion

theorem windows : ∃ a b, Window a b := window_of_expansion expansion

theorem tube :
    ∃ ε > 0, ∀ ξ : Curve 3, Weak ξ → Normalized (ξ 0) →
      ∀ w : Space 3, r2 w = 1 → Thin.transverse (ξ 0) w ≤ ε →
        ∀ t, 0 < t → ScaledD ξ t ≤ 4 := by
  obtain ⟨a,b,h⟩ := windows
  exact ⟨order 3*b,mul_pos (order_pos h3) h.width,h.near⟩

#print axioms expansion
#print axioms short
#print axioms windows
#print axioms tube

end Early

end Dual

end
end Landau.Sharp
