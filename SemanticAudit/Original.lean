module

public import Landau.PaperStatement

@[expose] public section

/-! Separate statement of the original open bound, importing only the
old statement file and its Mathlib prerequisites. -/

namespace Article
open MeasureTheory Landau
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- Exactly the former theorem's type, including implicit argument order. -/
def OriginalStatement : Prop :=
  ∀ {d : ℕ} {f : ℝ → Paper.V d → ℝ} {f₀ : Paper.V d → ℝ} {m s t : ℝ},
    2 ≤ d → Paper.Solution f f₀ → 0 < m → (∫ v, f₀ v) = m → 0 ≤ s → s ≤ t →
      Paper.production (f t) ≤ ENNReal.ofReal (Real.exp (-2*m*(t-s))) * Paper.production (f s)

end
end Article
