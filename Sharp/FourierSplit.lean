module
public import Sharp.BridgeConvolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



/-- Real scalar noise parameters with complex characteristic exponents. -/
def ExponentLaws (ψ : ℝ → ℂ) : Prop :=
  ∀ h : ℝ, 0 ≤ h → ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
    ∀ ξ, charFun P ξ = Complex.exp (h * ψ ξ)

variable {f : ℝ → ℝ} {L : ℝ} {ψ φ : ℝ → ℂ} {μ : ℝ → ℝ → Measure ℝ}

theorem noise_of_conv (A B : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ L) :
    shiftNoise (A ∗ B) f = shiftNoise A (shiftNoise B f) := by
  funext z
  have hm : Measurable (fun x : ℝ => f (z-x)) := hf.comp (by fun_prop)
  have hi : Integrable (fun x : ℝ => f (z-x)) (A ∗ B) :=
    (integrable_const L).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => hb _)
  unfold shiftNoise
  rw [integral_conv hi]
  simp only [sub_add_eq_sub_sub]

structure FourierSplitting (μ : ℝ → ℝ → Measure ℝ) (ψ φ : ℝ → ℂ) : Prop where
  prob : ∀ r l, 0 ≤ r → 0 ≤ l → IsProbabilityMeasure (μ r l)
  odd : ExponentLaws ψ
  even : ExponentLaws φ
  formula : ∀ r l, 0 ≤ r → 0 ≤ l → ∀ ξ,
    charFun (μ r l) ξ = charFun (μ 0 0) ξ * Complex.exp (r * ψ ξ + l * φ ξ)

def smoothedLine (μ : ℝ → ℝ → Measure ℝ) (f : ℝ → ℝ) (r l : ℝ) :=
  shiftNoise (μ r l) f

theorem fourier_increments (hμ : FourierSplitting μ ψ φ)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ L) :
    IndependentIncrements (smoothedLine μ f) := by
  constructor
  · intro r s hr hs
    obtain ⟨A,hA,hF⟩ := hμ.odd (s-r) (sub_nonneg.mpr hs)
    refine ⟨A,hA,?_⟩
    intro l hl
    have := hμ.prob r l hr hl
    have := hμ.prob s l (hr.trans hs) hl
    have he : μ s l = A ∗ (μ r l) := by
      apply Measure.ext_of_charFun
      funext ξ
      rw [charFun_conv,hF,hμ.formula s l (hr.trans hs) hl,hμ.formula r l hr hl,
        mul_left_comm,← Complex.exp_add]
      push_cast
      congr 2
      ring
    unfold smoothedLine
    rw [he,noise_of_conv _ _ hf hb]
  intro r s hr hs
  obtain ⟨A,hA,hF⟩ := hμ.even (s-r) (sub_nonneg.mpr hs)
  refine ⟨A,hA,?_⟩
  intro l hl
  have := hμ.prob l r hl hr
  have := hμ.prob l s hl (hr.trans hs)
  have he : μ l s = A ∗ (μ l r) := by
    apply Measure.ext_of_charFun
    funext ξ
    rw [charFun_conv,hF,hμ.formula l s hl (hr.trans hs),hμ.formula l r hl hr,
      mul_left_comm,← Complex.exp_add]
    push_cast
    congr 2
    ring
  unfold smoothedLine
  rw [he,noise_of_conv _ _ hf hb]

#print axioms fourier_increments

end
end Landau.Sharp
