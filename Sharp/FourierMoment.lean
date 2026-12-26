module

public import Sharp.FourierBridge
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace Landau.Sharp

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2200000

private def charMomentApprox (n : ℕ) (x : ℝ) : ℝ :=
  (1 - Real.cos (x / (n + 1))) * (n + 1)^2

private theorem charMomentApprox_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ charMomentApprox n x := by
  simp only [charMomentApprox]
  have hc := Real.cos_le_one (x / (n + 1))
  positivity

private theorem charMomentApprox_limit (x : ℝ) :
    Tendsto (fun n : ℕ => charMomentApprox n x) atTop (𝓝 (x^2/2)) := by
  by_cases hx : x = 0
  · subst x
    simp [charMomentApprox]
  · let y : ℕ → ℝ := fun n => x / (2 * ((n : ℝ) + 1))
    have hden : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop := by
      have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      exact hnat.const_mul_atTop (by norm_num)
    have hy : Tendsto y atTop (𝓝 0) := by
      dsimp [y]
      exact tendsto_const_nhds.div_atTop hden
    have hy_ne : Tendsto y atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hy, Filter.Eventually.of_forall ?_⟩
      intro n
      have hd : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
      simp [y, hx, hd]
    have hs : Tendsto (fun n => Real.sin (y n) / y n) atTop (𝓝 1) :=
      Real.tendsto_sin_div_nhdsNE_zero.comp hy_ne
    have hsq : Tendsto (fun n => (Real.sin (y n) / y n)^2) atTop (𝓝 1) := by
      simpa using hs.pow 2
    have hrep (n : ℕ) : charMomentApprox n x =
        (x^2/2) * (Real.sin (y n) / y n)^2 := by
      dsimp [charMomentApprox, y]
      have hdouble : 1 - Real.cos (2 * (x / (2 * ((n : ℝ) + 1)))) =
          2 * Real.sin (x / (2 * ((n : ℝ) + 1)))^2 := by
        have htrig := Real.cos_two_mul (x / (2 * ((n : ℝ) + 1)))
        nlinarith [Real.sin_sq_add_cos_sq (x / (2 * ((n : ℝ) + 1)))]
      have harg : x / (n + 1) = 2 * (x / (2 * ((n : ℝ) + 1))) := by
        field_simp
      rw [harg, hdouble]
      have hd : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [y, hx, hd]
    rw [show x^2/2 = (x^2/2) * 1 by ring]
    have hmul : Tendsto (fun n : ℕ => (x^2/2) * (Real.sin (y n) / y n)^2)
        atTop (𝓝 (x^2/2)) := by
      simpa using (tendsto_const_nhds.mul hsq :
        Tendsto (fun n : ℕ => (x^2/2) * (Real.sin (y n) / y n)^2)
          atTop (𝓝 ((x^2/2) * 1)))
    simpa only [mul_one] using
      hmul.congr' (Filter.Eventually.of_forall fun n => (hrep n).symm)

private theorem charFun_re_eq_integral_cos {P : Measure ℝ} [IsProbabilityMeasure P]
    (ξ : ℝ) : (charFun P ξ).re = ∫ x, Real.cos (x * ξ) ∂P := by
  rw [charFun_eq_integral_innerProbChar]
  have hbc : Integrable (fun x : ℝ => BoundedContinuousFunction.innerProbChar ξ x) P :=
    (BoundedContinuousFunction.innerProbChar ξ).integrable (μ := P)
  calc
    (∫ v, BoundedContinuousFunction.innerProbChar ξ v ∂P).re =
        ∫ x, (BoundedContinuousFunction.innerProbChar ξ x).re ∂P := (integral_re hbc).symm
    _ = ∫ x, Real.cos (x * ξ) ∂P := by
      congr 1
      funext x
      rw [BoundedContinuousFunction.innerProbChar_apply, Real.inner_apply]
      rw [Complex.exp_mul_I]
      simp [-Complex.ofReal_mul, Complex.cos_ofReal_re]

private theorem integral_one_sub_cos {P : Measure ℝ} [IsProbabilityMeasure P]
    (ξ : ℝ) : (∫ x, 1 - Real.cos (x * ξ) ∂P) = 1 - (charFun P ξ).re := by
  have hc : Integrable (fun x : ℝ => Real.cos (x * ξ)) P := by
    have hbc : Integrable (fun x : ℝ => BoundedContinuousFunction.innerProbChar ξ x) P :=
      (BoundedContinuousFunction.innerProbChar ξ).integrable (μ := P)
    have hr := hbc.re
    have heq : (fun x : ℝ => Real.cos (x * ξ)) =
        fun x => (BoundedContinuousFunction.innerProbChar ξ x).re := by
      funext x
      rw [BoundedContinuousFunction.innerProbChar_apply, Real.inner_apply]
      rw [Complex.exp_mul_I]
      simp [-Complex.ofReal_mul, Complex.cos_ofReal_re]
    exact heq ▸ hr
  rw [integral_sub (integrable_const 1) hc, integral_const,
    charFun_re_eq_integral_cos]
  simp

private theorem charMomentApprox_integral_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {K : ℝ} (hb : ∀ ξ : ℝ, 1 - (charFun P ξ).re ≤ K*ξ^2) (n : ℕ) :
    Integrable (charMomentApprox n) P ∧ ∫ x, charMomentApprox n x ∂P ≤ K := by
  have hg_meas : Measurable (charMomentApprox n) := by
    unfold charMomentApprox
    fun_prop
  have hg_bound (x : ℝ) : ‖charMomentApprox n x‖ ≤ 2 * ((n : ℝ) + 1)^2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (charMomentApprox_nonneg n x)]
    unfold charMomentApprox
    have hc := Real.neg_one_le_cos (x / (n + 1))
    nlinarith
  have hg_int : Integrable (charMomentApprox n) P := by
    apply (integrable_const (2 * ((n : ℝ) + 1)^2)).mono'
      hg_meas.aestronglyMeasurable
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (charMomentApprox_nonneg n x)] using hg_bound x
  let ξ : ℝ := 1 / ((n : ℝ) + 1)
  have hform : (fun x => charMomentApprox n x) =
      fun x => ((n : ℝ) + 1)^2 * (1 - Real.cos (x * ξ)) := by
    funext x
    dsimp [charMomentApprox, ξ]
    rw [show x / ((n : ℝ) + 1) = x * (1 / ((n : ℝ) + 1)) by ring]
    ring
  have h := hb ξ
  have hp : 0 < ((n : ℝ) + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg ((n : ℝ) + 1))
  have hcancel : ((n : ℝ) + 1)^2 * (1 / ((n : ℝ) + 1))^2 = 1 := by
    field_simp
  refine ⟨hg_int, ?_⟩
  calc
    ∫ x, charMomentApprox n x ∂P = ((n : ℝ) + 1)^2 * (1 - (charFun P ξ).re) := by
      rw [hform, integral_const_mul, integral_one_sub_cos]
    _ ≤ ((n : ℝ) + 1)^2 * (K * (1 / ((n : ℝ) + 1))^2) := by
      simpa [ξ, mul_assoc] using hmul
    _ = K * (((n : ℝ) + 1)^2 * (1 / ((n : ℝ) + 1))^2) := by ring
    _ = K := by rw [hcancel, mul_one]

theorem moment_of_char {P : Measure ℝ} [IsProbabilityMeasure P] {K : ℝ}
    (hk : 0 ≤ K)
    (hb : ∀ ξ : ℝ, 1 - (charFun P ξ).re ≤ K*ξ^2) :
    Integrable (fun x => x^2) P ∧ (∫ x, x^2 ∂P) ≤ 2*K := by
  let G : ℕ → ℝ → ℝ≥0∞ := fun n x => ENNReal.ofReal (charMomentApprox n x)
  have hGm (n : ℕ) : Measurable (G n) := by
    unfold G
    apply ENNReal.measurable_ofReal.comp
    unfold charMomentApprox
    fun_prop
  have hFatou := lintegral_liminf_le (μ := P) (u := atTop) (f := G) hGm
  have hpoint (x : ℝ) :
      Filter.liminf (fun n => G n x) atTop = ENNReal.ofReal (x^2/2) := by
    have ht := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (charMomentApprox_limit x))
    exact ht.liminf_eq
  have hleft : (∫⁻ x, ENNReal.ofReal (x^2/2) ∂P) =
      ∫⁻ x, Filter.liminf (fun n => G n x) atTop ∂P := by
    congr 1
    funext x
    exact (hpoint x).symm
  have hterm (n : ℕ) : ∫⁻ x, G n x ∂P ≤ ENNReal.ofReal K := by
    rw [← ofReal_integral_eq_lintegral_ofReal (charMomentApprox_integral_le hb n).1
      (Eventually.of_forall (charMomentApprox_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (charMomentApprox_integral_le hb n).2
  have hlim : Filter.liminf (fun n => ∫⁻ x, G n x ∂P) atTop ≤ ENNReal.ofReal K :=
    liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall hterm))
  have hhalf : (∫⁻ x, ENNReal.ofReal (x^2/2) ∂P) ≤ ENNReal.ofReal K :=
    hleft ▸ hFatou.trans hlim
  have hmoment_lintegral : (∫⁻ x, ENNReal.ofReal (x^2) ∂P) ≤ ENNReal.ofReal (2*K) := by
    calc
      (∫⁻ x, ENNReal.ofReal (x^2) ∂P) =
          2 * ∫⁻ x, ENNReal.ofReal (x^2/2) ∂P := by
            calc
              (∫⁻ x, ENNReal.ofReal (x^2) ∂P) =
                  ∫⁻ x, 2 * ENNReal.ofReal (x^2/2) ∂P := by
                    apply lintegral_congr
                    intro x
                    rw [show x^2 = (2:ℝ) * (x^2/2) by ring,
                      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
                    norm_num
              _ = 2 * ∫⁻ x, ENNReal.ofReal (x^2/2) ∂P :=
                lintegral_const_mul 2 (ENNReal.measurable_ofReal.comp (by fun_prop))
      _ ≤ 2 * ENNReal.ofReal K := by gcongr
      _ = ENNReal.ofReal (2*K) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
  have hnonneg : 0 ≤ᵐ[P] fun x : ℝ => x^2 := Eventually.of_forall (fun x => sq_nonneg x)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x^2) P := by fun_prop
  have hfinite : (∫⁻ x, ENNReal.ofReal (x^2) ∂P) ≠ ∞ := by
    apply ne_of_lt
    exact lt_of_le_of_lt hmoment_lintegral (ENNReal.ofReal_lt_top)
  have hint : Integrable (fun x : ℝ => x^2) P :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).mp hfinite
  have hreal : ENNReal.ofReal (∫ x, x^2 ∂P) ≤ ENNReal.ofReal (2*K) := by
    calc
      ENNReal.ofReal (∫ x, x^2 ∂P) = ∫⁻ x, ENNReal.ofReal (x^2) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hint hnonneg
      _ ≤ ENNReal.ofReal (2*K) := hmoment_lintegral
  refine ⟨hint, ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hk)).mp hreal

end
end Landau.Sharp
