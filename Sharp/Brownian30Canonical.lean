module
public import Sharp.BrownianSpectrum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace BridgeSpectrum

variable {q : ℕ} {ρ : ℝ → ℝ → Measure ℝ} {r l : ℝ} {c : ℝ≥0}

theorem unique_family (q : ℕ) : ∃! μ, SpectralFamily q μ := by
  obtain ⟨μ,hμ⟩ := spectral_existence q
  refine ⟨μ,hμ,?_⟩
  intro ν hν
  funext r l
  have := hμ.prob r l
  have := hν.prob r l
  exact Measure.ext_of_charFun (funext fun ξ => (hν.formula r l ξ).trans (hμ.formula r l ξ).symm)

/-- Identification at the level of measures allows zero added variance.
No ordinary Lebesgue density of the additional noise is assumed. -/
theorem sine_iff (h : SpectralFamily q ρ) (hr : 0 ≤ r) (hl : 0 ≤ l)
    (P : Measure ℝ) : SineLaw q c r l P ↔ P = ρ r l ∗ gaussianReal 0 c := by
  have := h.prob r l
  have hp : SineLaw q c r l (ρ r l ∗ gaussianReal 0 c) := by
    refine ⟨inferInstance,fun ξ => ?_⟩
    rw [charFun_conv,h.formula,max_eq_left hr,max_eq_left hl,
      charFun_gaussianReal,(sine_product q r l ξ).tprod_eq,mul_comm]
    simp [neg_div]
  constructor
  · rintro ⟨hP,hf⟩
    exact Measure.ext_of_charFun (funext fun ξ => (hf ξ).trans (hp.2 ξ).symm)
  rintro rfl
  exact hp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin q → ℝ≥0 → Ω → ℝ}

/-- One spectral family works for every shift and every nonnegative
variance. The null set in the conditioning endpoint may depend on them. -/
theorem identify (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) :
    ∃! μ, SpectralFamily q μ ∧
      ∀ (c : ℝ≥0) (z : Space q), ∀ᵐ w ∂volume,
        pathConditional P B c z w = μ (r2 (w+(2:ℝ) • z)) (r2 w) ∗ gaussianReal 0 c := by
  obtain ⟨μ,hμ,hu⟩ := unique_family q
  refine ⟨μ,⟨hμ,?_⟩,fun ν hν => hu ν hν.1⟩
  intro c z
  filter_upwards [brownian_spectrum hB hi c z] with w hw
  exact (sine_iff hμ (r2_nonneg _) (r2_nonneg _) _).mp hw

#print axioms unique_family
#print axioms sine_iff
#print axioms identify

end BridgeSpectrum
end
end Landau.Sharp
