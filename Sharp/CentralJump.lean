module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Filter ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem central_jump {τ : ℝ} (ht : 0 ≤ τ) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      ∀ ξ : ℝ, charFun P ξ = ((Real.sqrt (1 + τ * ξ ^ 2) : ℝ) : ℂ)⁻¹ := by
  let G := gaussianReal 0 1
  let P := (G.prod G).map (fun z : ℝ × ℝ => Real.sqrt τ * z.1 * z.2)
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  refine ⟨P, hP, ?_⟩
  intro ξ
  let F := fun z : ℝ × ℝ =>
    Complex.exp ((ξ : ℂ) * ((Real.sqrt τ * z.1 * z.2 : ℝ) : ℂ) * Complex.I)
  have hprod : Integrable F (G.prod G) := by
    apply Integrable.of_bound (by unfold F; fun_prop) 1
    filter_upwards with z
    simp [F, Complex.norm_exp]
  have hinner (x : ℝ) : (∫ y, F (x,y) ∂G) =
      ((Real.exp (-((ξ * Real.sqrt τ * x)^2) / 2) : ℝ) : ℂ) := by
    have he : (∫ y, F (x,y) ∂G) = charFun G (ξ * Real.sqrt τ * x) := by
      rw [charFun_apply_real]
      apply integral_congr_ae
      filter_upwards with y
      unfold F
      push_cast
      congr 1
      ring
    rw [he, charFun_gaussianReal, Complex.ofReal_exp]
    push_cast
    simp [neg_div]
  unfold P
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  change (∫ z, F z ∂G.prod G) = _
  rw [integral_prod _ hprod]
  simp_rw [hinner]
  rw [integral_complex_ofReal]
  unfold G
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have hmul (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (-((ξ * Real.sqrt τ * x)^2) / 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1+τ*ξ^2)/2) * x^2) := by
    simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one, mul_assoc,
      ← Real.exp_add]
    simp only [mul_pow, Real.sq_sqrt ht]
    ring_nf
  simp_rw [hmul]
  rw [integral_const_mul, integral_gaussian, ← Complex.ofReal_inv]
  have hq : 0 < 1 + τ * ξ ^ 2 := by positivity
  rw [show Real.pi / ((1 + τ * ξ ^ 2) / 2) = (2 * Real.pi) / (1 + τ * ξ ^ 2)
      by field_simp, Real.sqrt_div (by positivity)]
  congr 1
  field_simp


end
end Landau.Sharp
