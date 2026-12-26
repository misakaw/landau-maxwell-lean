module
public import Sharp.CentralSeries
public import Sharp.FourierKernel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The negative logarithm of the characteristic function, excluding the
independent Gaussian of variance c. -/
def spectralCost (q : ℕ) (r l ξ : ℝ) : ℝ :=
  q * centralSum bridgeScale ξ + r * jumpSum oddScales ξ + l * jumpSum evenScales ξ

/-- Extension by positive parts is only for joint measurability on the
ambient space. On the quadrant the original parameters are unchanged. -/
structure SpectralFamily (q : ℕ) (μ : ℝ → ℝ → Measure ℝ) : Prop where
  prob : ∀ r l, IsProbabilityMeasure (μ r l)
  formula : ∀ r l ξ, charFun (μ r l) ξ =
    (Real.exp (-spectralCost q (max r 0) (max l 0) ξ) : ℂ)

variable {q : ℕ} {μ : ℝ → ℝ → Measure ℝ}

theorem spectral_assembly
    (hB : ∃ B : Measure ℝ, IsProbabilityMeasure B ∧
      ∀ ξ, charFun B ξ = Complex.exp (-(q:ℂ) * (centralSum bridgeScale ξ : ℂ)))
    (ho : ExponentLaws (jumpExponent oddScales))
    (he : ExponentLaws (jumpExponent evenScales)) :
    ∃ μ, SpectralFamily q μ := by
  obtain ⟨B, hB', hb⟩ := hB
  choose P hp hpc using fun r => ho (max r 0) (le_max_right _ _)
  choose Q hq hqc using fun l => he (max l 0) (le_max_right _ _)
  refine ⟨fun r l => B ∗ P r ∗ Q l, fun r l => inferInstance, ?_⟩
  intro r l ξ
  rw [charFun_conv, charFun_conv, hb, hpc, hqc, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  unfold spectralCost jumpExponent
  push_cast
  congr 1
  ring

theorem spectral_splitting (h : SpectralFamily q μ)
    (ho : ExponentLaws (jumpExponent oddScales))
    (he : ExponentLaws (jumpExponent evenScales)) :
    FourierSplitting μ (jumpExponent oddScales) (jumpExponent evenScales) := by
  refine ⟨fun r l _ _ => h.prob r l, ho, he, ?_⟩
  intro r l hr hl ξ
  rw [h.formula, h.formula, max_eq_left hr, max_eq_left hl, max_self, Complex.ofReal_exp,
    Complex.ofReal_exp, ← Complex.exp_add]
  unfold spectralCost jumpExponent
  push_cast
  congr 1
  ring

theorem spectral_measurable (h : SpectralFamily q μ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => smoothedLine μ f z.1.1 z.1.2 z.2) := by
  refine measurable_smoothed_family h.prob ?_ hf
  intro ξ
  simp_rw [h.formula]
  unfold spectralCost
  fun_prop

def spectralVariance (q : ℕ) (r l : ℝ) : ℝ :=
  q * (∑' n, bridgeScale n) + r * (∑' n, oddScales n) + l * (∑' n, evenScales n)

theorem spectral_variance_control (q : ℕ) {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) :
    0 ≤ spectralVariance q r l ∧
    spectralVariance q r l ≤ spectralVariance q 1 1 * (1+r+l) := by
  have h₀ : 0 ≤ ∑' n, bridgeScale n := tsum_nonneg scales_bridge.nonneg
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) h₀
  have h2 : 0 ≤ ∑' n, oddScales n := tsum_nonneg scales_odd.nonneg
  have h3 : 0 ≤ ∑' n, evenScales n := tsum_nonneg scales_even.nonneg
  unfold spectralVariance
  refine ⟨by positivity, ?_⟩
  nlinarith only [h2,h3,mul_nonneg hr h3,mul_nonneg hl h2,mul_nonneg hr h1,mul_nonneg hl h1]

theorem spectral_char_bound (h : SpectralFamily q μ) {r l : ℝ}
    (hr : 0 ≤ r) (hl : 0 ≤ l) (ξ : ℝ) :
    1 - (charFun (μ r l) ξ).re ≤ spectralVariance q r l / 2 * ξ^2 := by
  rw [h.formula, max_eq_left hr, max_eq_left hl, Complex.ofReal_re]
  have h0 := Real.add_one_le_exp (-spectralCost q r l ξ)
  unfold spectralCost at h0 ⊢
  unfold spectralVariance
  linarith only [h0, mul_le_mul_of_nonneg_left (central_sum_bounds scales_bridge ξ).2
    (Nat.cast_nonneg (α := ℝ) q), mul_le_mul_of_nonneg_left (jump_bounds scales_odd ξ).2 hr,
    mul_le_mul_of_nonneg_left (jump_bounds scales_even ξ).2 hl]


end
end Landau.Sharp
