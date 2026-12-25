module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Statement in elementary coordinates

This file imports only Mathlib. The kernel, test equation and production
are specified here directly, before any result about the Landau equation
is imported. See PaperEquivalence.lean for the two-way identification and
Paper.lean for the proof.
-/

namespace Landau.Paper
open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false

abbrev V (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def radiusSq (x : V d) := ∑ i, x i ^ 2

def partialD (i : Fin d) (φ : V d → ℝ) (v : V d) :=
  fderiv ℝ φ v (fun j => if i = j then 1 else 0)

def A (x : V d) (i j : Fin d) :=
  ((if i = j then radiusSq x else 0) - x i * x j) / ((d:ℝ)-1)

/-- Weak collision integrand, with p = (v,w). -/
def collision (f φ : V d → ℝ) (p : V d × V d) :=
  f p.1 * f p.2 * ((∑ i, ∑ j, A (p.1-p.2) i j * partialD i (partialD j φ) p.1)
    - 2 * ∑ i, (p.1 i - p.2 i) * partialD i φ p.1)

def inTime (f : ℝ → V d → ℝ) (φ : V d → ℝ) (η : ℝ → ℝ) (t : ℝ) :=
  deriv η t * (∫ v, f t v * φ v) + η t * ∫ p, collision (f t) φ p

def Admissible (f : V d → ℝ) : Prop :=
  (∀ᵐ v, 0 ≤ f v) ∧ Integrable f ∧ Integrable (fun v => f v * radiusSq v)

/-- Admissible slices, weak continuity, and the integrated test equation.
There are no regularity, energy dissipation or entropy bounds in the input. -/
structure Solution (f : ℝ → V d → ℝ) (f₀ : V d → ℝ) : Prop where
  initial : f 0 =ᵐ[volume] f₀
  slices : ∀ t, 0 ≤ t → Admissible (f t)
  jointly : AEMeasurable (Function.uncurry f) ((volume.restrict (Ici (0:ℝ))).prod volume)
  bounded : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T, (∫ v, f t v * radiusSq v) ≤ C
  pairing : ∀ φ : V d → ℝ, Continuous φ → HasCompactSupport φ →
    ContinuousOn (fun t => ∫ v, f t v * φ v) (Ici 0)
  absolute : ∀ φ : V d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t, 0 ≤ t → Integrable (collision (f t) φ)
  equation : ∀ φ : V d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioi 0 →
    IntegrableOn (inTime f φ η) (Ici 0) ∧ (∫ t in Ici (0:ℝ), inTime f φ η t) = 0

/-- Distributional gradient of the nonnegative square root. -/
def RootGradient (f : V d → ℝ) (g : V d → V d) : Prop :=
  (∀ i, LocallyIntegrable (fun v => g v i) volume) ∧
    ∀ i (φ : V d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ v, g v i * φ v) = -(∫ v, Real.sqrt (f v) * partialD i φ v)

def form (x a : V d) := ∑ i, ∑ j, A x i j * (a i * a j)

/-- Extended integrals with respect to Lebesgue measure in both variables.
The infimum is +∞ if the distributional gradient does not exist. -/
def fisher (f : V d → ℝ) : ℝ≥0∞ :=
  4 * ⨅ (g : V d → V d) (_ : RootGradient f g),
    ∫⁻ v, ∫⁻ w, ENNReal.ofReal (f w * form (v-w) (g v))

def production (f : V d → ℝ) : ℝ≥0∞ :=
  fisher f - ENNReal.ofReal (d * (∫ v, f v)^2)

def scaled (m : ℝ) (f : V d → ℝ) := production f / (ENNReal.ofReal m)^2

end
end Landau.Paper
