module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# The external statement under audit

This module imports Mathlib alone. It does not use any Landau declarations.
Reference numbers are those of Jiang, Qiu, Hao and Liu, arXiv:2611.40863v1,
except for (5) and Theorem 1.3 of Tabary, arXiv:2601.03107v5.
-/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev V (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- Write the Euclidean squared length explicitly, independently of the product norm. -/
def lengthSq (v : V d) : ℝ := ∑ i, v i * v i

def mass (h : V d → ℝ) : ℝ := ∫ v, h v

def energy (h : V d → ℝ) : ℝ := ∫ v, lengthSq v * h v

def Admissible (h : V d → ℝ) : Prop :=
  (∀ᵐ v, 0 ≤ h v) ∧ Integrable h ∧ Integrable (fun v => lengthSq v * h v)

/-- Equation (1.1), the individual entries of a. -/
def a (z : V d) (i j : Fin d) : ℝ :=
  (lengthSq z * (if i = j then 1 else 0) - z i * z j) / (d - 1 : ℝ)

def derivAt (i : Fin d) (φ : V d → ℝ) (v : V d) : ℝ :=
  fderiv ℝ φ v (Pi.single i 1)

def K (φ : V d → ℝ) (v w : V d) : ℝ :=
  (∑ i, ∑ j, a (v - w) i j * derivAt i (derivAt j φ) v) -
  2 * ∑ i, (v - w) i * derivAt i φ v

def integrand (h φ : V d → ℝ) (p : V d × V d) : ℝ :=
  h p.1 * h p.2 * K φ p.1 p.2

def B (φ h : V d → ℝ) : ℝ := ∫ p, integrand h φ p

def pairing (h φ : V d → ℝ) : ℝ := ∫ v, h v * φ v

/-- Smooth time tests on the open half-line, represented by zero extension. -/
def TimeTest (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ IsCompact (tsupport η) ∧ tsupport η ⊆ Ioi 0

def timeIntegrand (f : ℝ → V d → ℝ) (φ : V d → ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv η t * pairing (f t) φ + η t * B φ (f t)

/-- Definition 2.2. The arbitrary values of f at negative times play no role. -/
structure Weak (f : ℝ → V d → ℝ) (f₀ : V d → ℝ) : Prop where
  initial : f 0 =ᵐ[volume] f₀
  slices : ∀ t ∈ Ici (0 : ℝ), Admissible (f t)
  jointly : AEMeasurable (fun p : ℝ × V d => f p.1 p.2)
    (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set (V d))))
  locally_bounded : ∀ T : ℝ, 0 ≤ T → BddAbove ((energy ∘ f) '' Icc 0 T)
  continuous : ∀ φ : V d → ℝ, Continuous φ → HasCompactSupport φ →
    ContinuousOn (fun t => pairing (f t) φ) (Ici 0)
  absolute : ∀ φ : V d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t ∈ Ici (0 : ℝ), Integrable (integrand (f t) φ)
  equation : ∀ φ : V d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ η : ℝ → ℝ, TimeTest η →
      IntegrableOn (timeIntegrand f φ η) (Ici 0) ∧ (∫ t in Ici 0, timeIntegrand f φ η t) = 0

/-- A nonnegative representative of any admissible density. -/
def rep (h : V d → ℝ) (v : V d) : ℝ := max (h v) 0

/-- Vector-valued local L¹ and the defining distributional test identity. -/
def Gradient (h : V d → ℝ) (g : V d → V d) : Prop :=
  LocallyIntegrable g volume ∧ ∀ (i : Fin d) (φ : V d → ℝ), ContDiff ℝ ∞ φ →
    HasCompactSupport φ → (∫ v, g v i * φ v) =
      -(∫ v, Real.sqrt (rep h v) * derivAt i φ v)

def qform (z x : V d) : ℝ := ∑ i, x i * ∑ j, a z i j * x j

def cost (h : V d → ℝ) (g : V d → V d) : ℝ≥0∞ :=
  ∫⁻ p : V d × V d, ENNReal.ofReal (rep h p.2 * qform (p.1 - p.2) (g p.1))

/-- Definition 2.3, equation (2.5). The infimum of the empty set is ∞. -/
def F (h : V d → ℝ) : ℝ≥0∞ :=
  ⨅ (g : V d → V d) (_ : Gradient h g), 4 * cost h g

def Dcl (h : V d → ℝ) : ℝ≥0∞ :=
  F h - ENNReal.ofReal (d * (mass h)^2)

/-- Normalization (5) from Tabary. -/
def Normalized (h : V d → ℝ) : Prop :=
  mass h = 1 ∧ (∀ i, (∫ v, v i * h v) = 0) ∧
    ∃ T : Fin d → ℝ, (∑ i, T i) = d ∧
      ∀ i j, (∫ v, v i * v j * h v) = if i = j then T i else 0

/-- The last question of §8, with the waiting time in Tabary 1.3 set to zero.
Use the closed production for the possibly rough input, as in Definition 2.3. -/
def Question : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ), Admissible f₀ → Normalized f₀ →
    ∀ f : ℝ → V d → ℝ, Weak f f₀ →
      ∀ α : ℝ, 0 < α → α < 2 → ∀ t : ℝ, 0 ≤ t →
        Dcl (f t) ≤ Dcl f₀ * ENNReal.ofReal (Real.exp (-α * t))

/-- No normalization or positivity of the mass appears in this stronger statement. -/
def AllMasses : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (f₀ : V d → ℝ) (f : ℝ → V d → ℝ), Weak f f₀ →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Dcl (f t) ≤ Dcl (f s) * ENNReal.ofReal (Real.exp (-2 * mass f₀ * (t - s)))

end
end Article
