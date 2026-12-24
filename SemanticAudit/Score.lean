module

public import SemanticAudit.Source

@[expose] public section

/-! The classical reading of the question, still independent of the proof library. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- Classical score following (1.2), without any continuity of the derivative. -/
structure ClassicalScore (h : V d → ℝ) (p : V d → V d) : Prop where
  positive : ∀ v, 0 < h v
  measurable : AEMeasurable p volume
  logDiff : Differentiable ℝ (fun v => Real.log (h v))
  gradient : ∀ v i, p v i = derivAt i (fun x => Real.log (h x)) v

/-- The double integral (1.2) with the same matrix as in (1.1). -/
def classicalD (h : V d → ℝ) (p : V d → V d) : ℝ≥0∞ :=
  ENNReal.ofReal (1/2) * ∫⁻ z : V d × V d,
    ENNReal.ofReal (h z.1 * h z.2 * qform (z.1 - z.2) (p z.1 - p z.2))

def Represents (h : V d → ℝ) (p : V d → V d) (k : V d → ℝ) : Prop :=
  h =ᵐ[volume] k ∧ ClassicalScore h p

/-- Any admissible input, with a classical value at every strictly positive time. -/
def PositiveValues : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ) (f : ℝ → V d → ℝ), Weak f f₀ → 0 < mass f₀ →
    ∀ t : ℝ, 0 < t →
      (∃ h p, Represents h p (f t)) ∧
      ∀ h p, Represents h p (f t) → classicalD h p = Dcl (f t) ∧ classicalD h p ≠ ⊤

/-- Version in terms of (1.2) at both ends, when the input itself has a score.
No finiteness, derivative bounds or higher differentiability are imposed. -/
def ClassicalQuestion : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ), Admissible f₀ → Normalized f₀ →
    ∀ f : ℝ → V d → ℝ, Weak f f₀ →
      ∀ α : ℝ, 0 < α → α < 2 → ∀ t : ℝ, 0 ≤ t →
        ∀ h₀ p₀ h p, Represents h₀ p₀ f₀ → Represents h p (f t) →
          classicalD h p ≤ classicalD h₀ p₀ * ENNReal.ofReal (Real.exp (-α * t))

/-- Mixed version: (2.5) at zero, (1.2) at every positive time. -/
def MixedQuestion : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ), Admissible f₀ → Normalized f₀ →
    ∀ f : ℝ → V d → ℝ, Weak f f₀ →
      ∀ α : ℝ, 0 < α → α < 2 → ∀ t : ℝ, 0 < t →
        (∃ h p, Represents h p (f t)) ∧
          ∀ h p, Represents h p (f t) →
            classicalD h p ≤ Dcl f₀ * ENNReal.ofReal (Real.exp (-α * t))

end
end Article
