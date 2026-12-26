module
public import Sharp.JumpSeries
public import Mathlib.Analysis.PSeries
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The index n starts at zero and represents the sine mode j = n+1. -/
def bridgeScale (n : ℕ) : ℝ := 2 / (((n:ℝ)+1)^2 * Real.pi^2)
def oddScales (n : ℕ) : ℝ := if Odd (n+1) then bridgeScale n else 0
def evenScales (n : ℕ) : ℝ := if Even (n+1) then bridgeScale n else 0

theorem scales_bridge : JumpScales bridgeScale := by
  constructor
  · intro n; unfold bridgeScale; positivity
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (by decide : 1 < (2:ℕ)))
  refine (h.mul_left (2 / Real.pi^2)).congr ?_
  intro n
  unfold bridgeScale
  push_cast
  field_simp

theorem scales_odd : JumpScales oddScales := by
  have h : ∀ n, 0 ≤ oddScales n ∧ oddScales n ≤ bridgeScale n := by
    intro n
    unfold oddScales
    split <;> simp [scales_bridge.nonneg]
  exact ⟨fun n => (h n).1, Summable.of_nonneg_of_le (fun n => (h n).1)
    (fun n => (h n).2) scales_bridge.summable⟩

theorem scales_even : JumpScales evenScales := by
  have h : ∀ n, 0 ≤ evenScales n ∧ evenScales n ≤ bridgeScale n := by
    intro n
    unfold evenScales
    split <;> simp [scales_bridge.nonneg]
  exact ⟨fun n => (h n).1, Summable.of_nonneg_of_le (fun n => (h n).1)
    (fun n => (h n).2) scales_bridge.summable⟩

theorem single_exponent {τ : ℝ} (ht : 0 ≤ τ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hp : ∀ ξ : ℝ, charFun P ξ = (1 + (τ : ℂ) * (ξ : ℂ)^2)⁻¹) :
    ExponentLaws (fun ξ => -(jumpTerm τ ξ : ℂ)) := by
  have he : (fun ξ => -(jumpTerm τ ξ : ℂ)) =
      (fun ξ => (charFun P ξ - 1)/2) := by
    funext ξ
    rw [hp]
    have hn : 1 + (τ : ℂ) * (ξ : ℂ)^2 ≠ 0 := by
      exact_mod_cast (show (1:ℝ) + τ * ξ^2 ≠ 0 by positivity)
    unfold jumpTerm
    push_cast
    field_simp
    ring
  rw [he]
  exact poisson_exponent P


end
end Landau.Sharp
