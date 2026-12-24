module

public import SemanticAudit.Literal

@[expose] public section

/-! Two deliberately restricted tests for a possible loss of generality. -/

namespace Article
open MeasureTheory
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false

/-- This regularity at zero is deliberately imposed for a separate test.
It is absent from the full question. -/
def RegularPath {d : ℕ} (f : ℝ → V d → ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → ContDiff ℝ ∞ (f u) ∧ (∀ x, 0 < f u x) ∧ TabaryD (f u) ≠ ⊤

def SmoothQuestion : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ f : ℝ → V d → ℝ, Admissible (f 0) → Normalized (f 0) →
    Weak f (f 0) → RegularPath f →
      ∀ α : ℝ, 0 < α → α < 2 → ∀ t : ℝ, 0 ≤ t →
        TabaryD (f t) ≤ TabaryD (f 0) * ENNReal.ofReal (Real.exp (-α*t))

/-- A direct version with only Tabary's original operators, an everywhere
positive, smooth input, and finite classical productions. -/
def SmoothPDEQuestion : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ f g : ℝ → V d → ℝ, Admissible (f 0) → Normalized (f 0) →
    TabaryCauchy f g (f 0) → RegularPath f →
      ∀ α : ℝ, 0 < α → α < 2 → ∀ t : ℝ, 0 ≤ t →
        TabaryD (f t) ≤ TabaryD (f 0) * ENNReal.ofReal (Real.exp (-α*t))

end
end Article
