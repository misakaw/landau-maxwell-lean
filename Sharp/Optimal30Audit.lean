module
public import Sharp.Optimal30Exact
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Optimal
variable {d : ℕ}

open Landau.Velocity.Walk Landau.Dynamics Landau.Paper Landau.Paper.TwoBeamAudit
variable {ν : Curve d} {t C : ℝ} {f : ℝ → V d → ℝ}

/-- The time range, admissible data, energy normalization and the
closed production are explicit. This is definitional equality with
the iterated supremum, before any conversion to real numbers. -/
theorem physical_supremum (hd : 2 ≤ d) :
    (⨆ (s : ℝ) (_ : 0 < s), ENNReal.ofReal (Real.exp (2*s)-1) *
      (⨆ (g : ℝ → V d → ℝ)
        (_ : Paper.Solution g (g 0) ∧ ContDiff ℝ ∞ (g 0) ∧ (∀ x, 0 < g 0 x) ∧
          (∫ x, g 0 x) = 1 ∧ (∀ i, (∫ x, g 0 x * x i) = 0) ∧
          (∫ x, g 0 x * (∑ i, x i ^ 2)) = d),
        Paper.fisher (g s) - ENNReal.ofReal ((d:ℝ) * (∫ x, g s x)^2))) =
      (d:ℝ≥0∞)+1 :=
  exact_value hd

/-- The sharp estimate and its converse with all quantifiers visible.
The lower witnesses may vary with time. -/
theorem optimal_iff (hd : 2 ≤ d) :
    (∀ g : ℝ → V d → ℝ, Paper.Solution g (g 0) → ContDiff ℝ ∞ (g 0) →
      (∀ x, 0 < g 0 x) → (∫ x, g 0 x) = 1 → (∀ i, (∫ x, g 0 x * x i) = 0) →
      (∫ x, g 0 x * (∑ i, x i ^ 2)) = d →
      ∀ s, 0 < s → ENNReal.ofReal (Real.exp (2*s)-1) * Paper.production (g s) ≤
        ENNReal.ofReal C) ↔ (d:ℝ)+1 ≤ C := by
  constructor
  · intro h
    have hsup : allTimes d ≤ ENNReal.ofReal C := by
      refine iSup_le fun s => iSup_le fun hs => ?_
      unfold atTime
      rw [ENNReal.mul_iSup]
      refine iSup_le fun g => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le ?_
      rintro ⟨hw,hs₀,hp,hu,hm,he⟩
      exact h g hw hs₀ hp hu hm he s hs
    rw [exact_value hd,← ENNReal.ofReal_natCast,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) zero_le_one] at hsup
    exact (ENNReal.ofReal_le_ofReal_iff'.mp hsup).resolve_right (not_le.mpr (by positivity))
  intro h g hw hs₀ hp hu hm he s hs
  have hn := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_natCast,
    ENNReal.ofReal_one] at hn
  exact (bound hd ⟨hw,hs₀,hp,hu,hm,he⟩ hs).trans hn

#print axioms physical_supremum
#print axioms optimal_iff

end Optimal
end
end Landau.Sharp
