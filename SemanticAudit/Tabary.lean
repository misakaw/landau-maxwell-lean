module

public import SemanticAudit.Score

@[expose] public section

/-! Tabary v5, formula (2) and the zero-wait reading of Theorem 1.3. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- Component i of (∇ᵥ−∇𝓌) log(h(v)h(w)) from Tabary (2). -/
def pairGradient (h : V d → ℝ) (v w : V d) (i : Fin d) : ℝ :=
  derivAt i (fun z => Real.log (h z * h w)) v -
    derivAt i (fun z => Real.log (h v * h z)) w

/-- Tabary (2), with the interaction potential identically one. The two velocity
variables are integrated together and the tensor contraction is written as a sum. -/
def TabaryD (h : V d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/2) * ∫⁻ z : V d × V d, ENNReal.ofReal
    ((∑ i, ∑ j, a (z.1-z.2) i j *
      (pairGradient h z.1 z.2 i * pairGradient h z.1 z.2 j)) * h z.1 * h z.2)

/-- The estimate with the log-product formula itself at both ends. As in JQHL
we use representatives where that expression is defined, never log of a zero. -/
def TabaryQuestion : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ), Admissible f₀ → Normalized f₀ →
    ∀ (f : ℝ → V d → ℝ), Weak f f₀ →
    ∀ α : ℝ, 0 < α → α < 2 → ∀ t : ℝ, 0 ≤ t →
    ∀ h₀ p₀ h p, Represents h₀ p₀ f₀ → Represents h p (f t) →
      TabaryD h ≤ TabaryD h₀ * ENNReal.ofReal (Real.exp (-α * t))

/-- For a rough input, (2.5) is used at time zero. A representative realizing
Tabary (2) exists at each positive time, independently of the input score. -/
def TabaryMixed : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ), Admissible f₀ → Normalized f₀ →
    ∀ (f : ℝ → V d → ℝ), Weak f f₀ →
    ∀ α : ℝ, 0 < α → α < 2 → ∀ t : ℝ, 0 < t →
      (∃ h p, Represents h p (f t)) ∧ ∀ h p, Represents h p (f t) →
        TabaryD h ≠ ⊤ ∧ TabaryD h ≤ Dcl f₀ * ENNReal.ofReal (Real.exp (-α*t))

end
end Article
