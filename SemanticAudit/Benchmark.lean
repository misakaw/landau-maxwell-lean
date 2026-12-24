module

public import SemanticAudit.Tabary

@[expose] public section

/-! Comparison targets stated independently of the Landau library. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- The conclusions in Theorem 1.1 of Jiang et al., retained for a direct
comparison with the exponential claim at the end of the paper. -/
def EarlierTheorem : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ), Admissible f₀ →
    ∀ (f : ℝ → V d → ℝ), Weak f f₀ →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → Dcl (f t) ≤ Dcl (f s)) ∧
      Tendsto (fun t => Dcl (f t)) (𝓝[>] (0 : ℝ)) (𝓝 (Dcl f₀)) ∧
      (0 < mass f₀ →
        (∀ t : ℝ, 0 < t →
          (∃ h p, Represents h p (f t)) ∧
          ∀ h p, Represents h p (f t) → classicalD h p = Dcl (f t) ∧ classicalD h p ≠ ⊤) ∧
        ∀ s t : ℝ, 0 < s → s ≤ t → ∀ h p k q, Represents h p (f s) →
          Represents k q (f t) → classicalD k q ≤ classicalD h p) ∧
      (mass f₀ = 0 → ∀ t : ℝ, 0 ≤ t → f t =ᵐ[volume] 0 ∧ Dcl (f t) = 0)

/-- An initial datum has a solution, and uniqueness holds for every fixed
nonnegative time, not just outside an exceptional set of times. -/
def WellPosed : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ), Admissible f₀ →
    ∃ f, Weak f f₀ ∧ ∀ g, Weak g f₀ → ∀ t, 0 ≤ t → f t =ᵐ[volume] g t

/-- This reading quantifies over all representatives and all scores,
even at the initial time, whenever those scores exist. -/
def AllClassicalValues : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ k : V d → ℝ, Admissible k →
    ∀ h p, Represents h p k → classicalD h p = Dcl k

/-- Deterministic time-integral formulation used in the comparison in §8.
All integrals in the time primitive are asserted to exist as Lebesgue integrals. -/
structure Integrated (f : ℝ → V d → ℝ) (f₀ : V d → ℝ) : Prop where
  initial : f 0 =ᵐ[volume] f₀
  slices : ∀ t ∈ Ici (0 : ℝ), Admissible (f t)
  jointly : AEMeasurable (fun p : ℝ × V d => f p.1 p.2)
    (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set (V d))))
  locally_bounded : ∀ T : ℝ, 0 ≤ T → BddAbove ((energy ∘ f) '' Icc 0 T)
  continuous : ∀ φ : V d → ℝ, Continuous φ → HasCompactSupport φ →
    ContinuousOn (fun t => pairing (f t) φ) (Ici 0)
  balance : ∀ φ : V d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t : ℝ, 0 ≤ t →
    IntegrableOn (fun u => B φ (f u)) (Icc 0 t) ∧
      pairing (f t) φ - pairing f₀ φ = ∫ u in Icc 0 t, B φ (f u)

def SameTimeEquation : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ) (f : ℝ → V d → ℝ), Integrated f f₀ ↔ Weak f f₀

/-- A single proposition covering the formal readings checked in this directory. -/
def Benchmark : Prop :=
  Question ∧ MixedQuestion ∧ ClassicalQuestion ∧ AllMasses ∧ PositiveValues ∧
    AllClassicalValues ∧ EarlierTheorem ∧ WellPosed ∧ SameTimeEquation ∧
    TabaryQuestion ∧ TabaryMixed

end
end Article
