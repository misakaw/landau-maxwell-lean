module
public import Sharp.FourierBridge
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Exponential
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Real Complex ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

lemma charFun_expMeasure_one (ξ : ℝ) :
    charFun (expMeasure 1) ξ = (1 - (ξ : ℂ) * Complex.I)⁻¹ := by
  rw [charFun_apply_real, expMeasure, gammaMeasure,
    show volume.withDensity (gammaPDF 1 1) =
      volume.withDensity (fun x => ENNReal.ofReal (gammaPDFReal 1 1 x)) from rfl]
  change (∫ x, Complex.exp ((ξ : ℂ) * (x : ℂ) * I) ∂volume.withDensity
    (ENNReal.ofReal ∘ gammaPDFReal 1 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (μ := volume)
      (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 1))
      (by filter_upwards [] with x; simp)]
  have hfun : ∀ x : ℝ, (ENNReal.ofReal (gammaPDFReal 1 1 x)).toReal •
      Complex.exp ((ξ : ℂ) * (x : ℂ) * I) =
      if (0 : ℝ) ≤ x then Complex.exp ((-1 + (ξ : ℂ) * I) * (x : ℂ)) else 0 := by
    intro x
    by_cases hx : (0 : ℝ) ≤ x
    · have he : (ENNReal.ofReal (gammaPDFReal 1 1 x)).toReal = Real.exp (-x) := by
        simp [gammaPDFReal, hx, Real.exp_nonneg]
      rw [he]
      change (Real.exp (-x) : ℂ) * Complex.exp ((ξ : ℂ) * (x : ℂ) * I) = _
      simp [hx]
      rw [← Complex.exp_add]
      congr 1
      ring
    · simp [gammaPDFReal, hx]
  calc
    (∫ x, ((ENNReal.ofReal ∘ gammaPDFReal 1 1) x).toReal •
        Complex.exp ((ξ : ℂ) * (x : ℂ) * I) ∂volume) =
      ∫ x : ℝ, (if 0 ≤ x then Complex.exp ((-1 + (ξ : ℂ) * I) * (x : ℂ)) else 0) ∂volume :=
        integral_congr_ae (ae_of_all volume hfun)
    _ = (1 - (ξ : ℂ) * I)⁻¹ := by
      rw [show (fun x : ℝ => if 0 ≤ x then Complex.exp ((-1 + (ξ : ℂ) * I) * (x : ℂ)) else 0) =
        Set.indicator (Ici (0 : ℝ)) (fun x : ℝ => Complex.exp ((-1 + (ξ : ℂ) * I) * (x : ℂ))) by
          funext x; simp [Set.indicator]]
      rw [integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici]
      rw [integral_exp_mul_complex_Ioi (a := -1 + ξ * I) (by simp) 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [show (-1 : ℂ) + (ξ : ℂ) * I = -(1 - (ξ : ℂ) * I) by ring,
        neg_div_neg_eq, one_div]

theorem laplace_jump {τ : ℝ} (ht : 0 ≤ τ) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      ∀ ξ : ℝ, charFun P ξ = (1 + (τ : ℂ) * (ξ : ℂ)^2)⁻¹ := by
  let E : Measure ℝ := expMeasure 1
  let D : Measure ℝ := E ∗ E.map (-1 * ·)
  let P : Measure ℝ := D.map (Real.sqrt τ * ·)
  have hE : IsProbabilityMeasure E := by
    dsimp [E]
    exact isProbabilityMeasure_expMeasure (by norm_num)
  have hD : IsProbabilityMeasure D := by
    dsimp [D]
    infer_instance
  have hP : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  refine ⟨P, hP, ?_⟩
  intro ξ
  rw [show P = D.map (Real.sqrt τ * ·) by rfl, charFun_map_mul,
    show D = E ∗ E.map (-1 * ·) by rfl, charFun_conv,
    show E = expMeasure 1 by rfl, charFun_expMeasure_one,
    charFun_map_mul]
  rw [show -1 * (Real.sqrt τ * ξ) = -(Real.sqrt τ * ξ) by ring,
    charFun_expMeasure_one]
  rw [Complex.ofReal_neg, neg_mul, sub_neg_eq_add, ← mul_inv, mul_comm (1 - _) _,
    ← sq_sub_sq, one_pow,
    mul_pow, Complex.I_sq, mul_neg_one, sub_neg_eq_add, ← Complex.ofReal_pow,
    show (Real.sqrt τ * ξ)^2 = τ * ξ^2 by rw [mul_pow, Real.sq_sqrt ht]]
  push_cast
  rfl

end
end Landau.Sharp
