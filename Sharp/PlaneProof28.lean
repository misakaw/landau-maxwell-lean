module
public import Sharp.PlaneHeat28Original
public import Sharp.PlaneCert28Model
public import Sharp.PlaneODE28StateEq
public import Sharp.SharpShortTime28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Planar

open PlaneAxis PlaneMix PlaneHeat Landau.Velocity.Atom Landau.Dynamics
open Landau.Paper.TwoBeamAudit

theorem beam : BeamComparison := comparison_of_model model_stateEquation

/-- A sharp bound at all sufficiently small times, uniform in the original
initial datum. The supremum approaches the bound as t tends to zero. -/
theorem early :
    (∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum 2 t ≤ 3) ∧
      Tendsto (scaledSupremum 2) (𝓝[>] (0:ℝ)) (𝓝 3) := by
  refine ⟨PlaneBox.early_fixed beam,?_⟩
  have h := sharp_short_time (d:=2) le_rfl
  norm_num at h
  exact h

theorem after (ht : 0 < t) (hs : 3/25 ≤ scale t) : scaledSupremum 2 t ≤ 3 :=
  fixed_after beam ht hs

theorem original_after (ht : 0 < t) (hs : 3/25 ≤ scale t) :
    ENNReal.ofReal (Real.exp (2*t)-1) *
      (⨆ (f : ℝ → Paper.V 2 → ℝ) (_ : testData f), Paper.production (f t)) ≤ 3 := by
  rw [Peak.physical_time le_rfl ht]
  exact (ENNReal.ofReal_le_ofReal (after ht hs)).trans_eq (by norm_num)

theorem necessary {ξ : Curve 2} {j : Fin 2}
    (hn : MomentFlow ξ) (ht : 0 < t) (hj : diffusivity (ξ 0) j ≤ 1)
    (hv : 3 < ScaledD ξ t) :
    scale t < 3/25 ∧ 5/4*(scale t)^3 < diffusivity (ξ 0) j ∧
    diffusivity (ξ 0) j < scale t*(3/5-4*scale t) ∧ diffusivity (ξ 0) j < 9/400 :=
  window_of_violation beam hn ht hj hv

theorem outside {ξ : Curve 2} {j : Fin 2}
    (hn : MomentFlow ξ) (ht : 0 < t) (hj : diffusivity (ξ 0) j ≤ 1)
    (he : 3/25 ≤ scale t ∨ 9/400 ≤ diffusivity (ξ 0) j ∨
        diffusivity (ξ 0) j ≤ 5/4*(scale t)^3 ∨
        scale t*(3/5-4*scale t) ≤ diffusivity (ξ 0) j) :
    ScaledD ξ t ≤ 3 := by
  by_contra! hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := necessary hn ht hj hv
  exact he.elim h₁.not_ge (fun h => h.elim h₄.not_ge (fun h' => h'.elim h₂.not_ge h₃.not_ge))

/-- The sharp all-time supremum over every sufficiently narrow
neighborhood of the rank-one covariance cone. -/
theorem near_rank_one :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ b ∈ Ioc 0 ε,
      IsLUB {v | ∃ t : ℝ, 0 < t ∧ Tube.scaled 2 b t = v} 3 ∧
      Tendsto (Tube.scaled 2 b) (𝓝[>] (0:ℝ)) (𝓝 3) :=
  PlaneBox.sharp_tube beam convex_segment forward_of_late

theorem six_point :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ P : Experiment 2,
      Twin.bestConstant 2 = 3 ↔ LocalTest P ε :=
  local_iff beam

/-- Exact equivalence using the physical production, preserving both
the initial-data class and the quantifier over all positive times. -/
theorem physical :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ P : Experiment 2,
      (∀ f : ℝ → Paper.V 2 → ℝ, testData f → ∀ t : ℝ, 0 < t →
        ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ 3) ↔ LocalTest P ε :=
  local_physical beam

#print axioms beam
#print axioms early
#print axioms original_after
#print axioms outside
#print axioms near_rank_one
#print axioms six_point
#print axioms physical

end Planar

end
end Landau.Sharp
