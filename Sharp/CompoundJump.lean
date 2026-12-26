module
public import Sharp.FourierBridge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem jump_power (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ ∀ ξ, charFun Q ξ = charFun P ξ ^ n := by
  induction n with
  | zero =>
    refine ⟨Measure.dirac 0, inferInstance, ?_⟩
    intro ξ
    simp [charFun_dirac]
  | succ n ih =>
    obtain ⟨Q, hQ, h⟩ := ih
    exact ⟨Q ∗ P, inferInstance, fun ξ => by rw [charFun_conv, h, pow_succ]⟩

/-- Compound Poisson noise with rate h/2 and arbitrary real jump distribution. -/
theorem poisson_exponent (P : Measure ℝ) [IsProbabilityMeasure P] :
    ExponentLaws (fun ξ => (charFun P ξ - 1)/2) := by
  intro h hh
  let u := h/2
  have hu : 0 ≤ u := by unfold u; positivity
  let w := fun n : ℕ => Real.exp (-u) * (u^n / (n.factorial : ℝ))
  have hw : ∀ n, 0 ≤ w n := by intro n; unfold w; positivity
  have hs : HasSum w 1 := by
    have he := (NormedSpace.expSeries_div_hasSum_exp u).mul_left (Real.exp (-u))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
    exact he
  choose Q hQ hc using jump_power P
  let M := Measure.sum (fun n => ENNReal.ofReal (w n) • Q n)
  have hM : IsProbabilityMeasure M := by
    constructor
    unfold M
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hs.summable, hs.tsum_eq, ENNReal.ofReal_one]
  refine ⟨M, hM, ?_⟩
  intro ξ
  let F : ℝ → ℂ := fun x => Complex.exp (ξ * (x : ℂ) * Complex.I)
  have hi : Integrable F M := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold F; fun_prop) ?_
    exact ae_of_all _ fun x => by simp [F, Complex.norm_exp]
  have he := (NormedSpace.expSeries_div_hasSum_exp ((u : ℂ)*charFun P ξ)).mul_left
    (Complex.exp (-(u : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at he
  have heq : -(u : ℂ) + (u : ℂ)*charFun P ξ = h * ((charFun P ξ - 1)/2) := by
    unfold u
    push_cast
    ring
  rw [charFun_apply_real, integral_sum_measure hi, ← heq, ← he.tsum_eq]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw n), Complex.real_smul]
  have hF : (∫ x, F x ∂Q n) = charFun P ξ ^ n := by
    rw [← hc n, charFun_apply_real]
  rw [hF]
  unfold w
  push_cast
  rw [mul_pow]
  ring


end
end Landau.Sharp
