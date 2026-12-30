module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/- An overall mean of zero does not imply componentwise centering.
   Both component variances equal one for every coupling. -/
namespace Landau.Sharp.CenteringTest
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000

def g (a : ℝ) := gaussianPDFReal a 1
def pair (x : ℝ) := (g 1 x + g (-1) x)/2
def score (p : ℝ → ℝ) (x : ℝ) := deriv (fun y => Real.log (p y)) x
def difference (x : ℝ) := (g 1 x - g (-1) x)/(g 1 x + g (-1) x)
def cost (x : ℝ) := pair x * (difference x)^2

theorem mass (a : ℝ) : (∫ x, g a x) = 1 :=
  integral_gaussianPDFReal_eq_one a one_ne_zero

theorem positive (a x : ℝ) : 0 < g a x :=
  gaussianPDFReal_pos a 1 x one_ne_zero

theorem integrable_g (a : ℝ) : Integrable (g a) := integrable_gaussianPDFReal a 1

theorem first (a : ℝ) :
    Integrable (fun x => g a x * x) ∧ (∫ x, g a x * x) = a := by
  have h : Integrable (fun x : ℝ => x) (gaussianReal a 1) :=
    integrable_of_mem_interior_integrableExpSet (by simp)
  rw [gaussianReal_of_var_ne_zero a one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  have he := integral_id_gaussianReal (μ:=a) (v:=1)
  rw [integral_gaussianReal_eq_integral_smul (f:=fun x => x) one_ne_zero] at he
  exact ⟨by simpa only [toReal_gaussianPDF,smul_eq_mul,g] using h,he⟩

theorem centered :
    (∫ x, pair x) = 1 ∧ Integrable (fun x => pair x * x) ∧
    (∫ x, pair x * x) = 0 := by
  have h : (fun x => pair x * x) =
      (fun x => (g 1 x * x + g (-1) x * x)/2) := by
    funext x
    unfold pair
    ring
  rw [h]
  refine ⟨?_,((first 1).1.add (first (-1)).1).div_const 2,?_⟩
  · unfold pair
    rw [integral_div,integral_add (integrable_g _) (integrable_g _),mass,mass]
    norm_num
  · rw [integral_div,integral_add (first 1).1 (first (-1)).1,(first 1).2,(first (-1)).2]
    norm_num

theorem deriv_g (a x : ℝ) : HasDerivAt (g a) ((a-x)*g a x) x := by
  have h := (((((hasDerivAt_id' x).sub_const a).pow 2).neg.div_const 2).exp).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹)
  unfold g
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one]
  convert h using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

theorem score_difference (x : ℝ) :
    score pair x - score (g 0) x = difference x := by
  have h1 := positive 1 x
  have h2 := positive (-1) x
  have hs : 0 < g 1 x + g (-1) x := add_pos h1 h2
  have hp : 0 < pair x := half_pos hs
  have he := ((((deriv_g 1 x).add (deriv_g (-1) x)).div_const 2).log hp.ne').deriv
  have hz := ((deriv_g 0 x).log (positive _ _).ne').deriv
  unfold score
  rw [show deriv (fun y => Real.log (pair y)) x = _ from he,
    show deriv (fun y => Real.log (g 0 y)) x = _ from hz]
  have h0 := (positive 0 x).ne'
  unfold difference
  simp only [Pi.add_apply]
  field_simp
  ring

theorem gap_ne : difference 1 ≠ 0 := by
  have hs := add_pos (positive 1 1) (positive (-1) 1)
  have h : g (-1) 1 < g 1 1 := by
    unfold g gaussianPDFReal
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply Real.exp_lt_exp.mpr
    norm_num
  exact div_ne_zero (sub_ne_zero.mpr h.ne') hs.ne'

theorem cont_g (a : ℝ) : Continuous (g a) :=
  continuous_iff_continuousAt.mpr fun x => (deriv_g a x).continuousAt

theorem pos_risk :
    Integrable (fun x => pair x * (score pair x - score (g 0) x)^2) ∧
    0 < ∫ x, pair x * (score pair x - score (g 0) x)^2 := by
  simp_rw [score_difference]
  have hg (x : ℝ) : 0 < g 1 x + g (-1) x := add_pos (positive _ _) (positive _ _)
  have hp (x : ℝ) : 0 < pair x := half_pos (hg x)
  have hc : Continuous cost := by
    have hsum := (cont_g 1).add (cont_g (-1))
    have hdiff : Continuous difference :=
      ((cont_g 1).sub (cont_g (-1))).div hsum fun x => (hg x).ne'
    exact (hsum.div_const 2).mul (hdiff.pow 2)
  have hn : 0 ≤ cost := fun x => mul_nonneg (hp x).le (sq_nonneg _)
  have hi : Integrable pair := ((integrable_g 1).add (integrable_g (-1))).div_const 2
  have ht : Integrable cost := by
    apply hi.mono' hc.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (hn x)]
    have hs : (difference x)^2 ≤ 1 := by
      unfold difference
      rw [div_pow,div_le_iff₀ (sq_pos_of_pos (hg x)),one_mul]
      nlinarith [mul_pos (positive 1 x) (positive (-1) x)]
    exact mul_le_of_le_one_right (hp x).le hs
  exact ⟨ht,integral_pos_of_integrable_nonneg_ne_zero (x:=1) hc ht hn
    (mul_ne_zero (hp 1).ne' (pow_ne_zero 2 gap_ne))⟩

/-- A centered mixture of translated normals and the standard normal.
    Their latent variances are both identically 1. Any coupling has zero
    mean-squared variance gap, but the score risk is strictly positive. -/
theorem aggregate_centering_fails (C : ℝ) :
    (∫ x, pair x) = 1 ∧ (∫ x, g 0 x) = 1 ∧
    (∫ x, pair x * x) = 0 ∧ (∫ x, g 0 x * x) = 0 ∧
    Integrable (fun x => pair x * x) ∧ Integrable (fun x => g 0 x * x) ∧
    Integrable (fun x => pair x * (score pair x - score (g 0) x)^2) ∧
    C * (1 - 1)^2 < ∫ x, pair x * (score pair x - score (g 0) x)^2 := by
  exact ⟨centered.1, mass 0, centered.2.2, (first 0).2, centered.2.1,
    (first 0).1, pos_risk.1, by simpa using pos_risk.2⟩

#print axioms aggregate_centering_fails
end
end Landau.Sharp.CenteringTest
