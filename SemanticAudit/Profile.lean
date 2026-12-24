module

public import SemanticAudit.Source

@[expose] public section

/-! Two statements about a completely arbitrary dimension and time dependent
multiplier. No monotonicity, continuity, positivity or finiteness is built in. -/

namespace Article
open MeasureTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false

def InputBound (w : ℕ → ℝ → ℝ≥0∞) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ f₀ : V d → ℝ, Admissible f₀ → Normalized f₀ →
    ∀ f, Weak f f₀ → ∀ t : ℝ, 0 ≤ t → Dcl (f t) ≤ Dcl f₀ * w d t

def PairBound (w : ℕ → ℝ → ℝ≥0∞) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ) (f : ℝ → V d → ℝ), Weak f f₀ →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Dcl (f t) ≤ Dcl (f s) * w d (mass f₀ * (t-s))

end
end Article
