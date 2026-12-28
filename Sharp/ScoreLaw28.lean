module
public import Sharp.AngleLaw28Noncentral
public import Sharp.ScoreMom28Eval
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open ProbabilityTheory
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ScoreLaw28
open AngleMix

lemma gauss_one_factorization (z : Space 2) :
    gauss (d := 2) 1 z = ∏ i : Fin 2, gaussianPDFReal 0 1 (z i) := by
  rw [gauss, gaussianPDFReal_def]
  rw [show -r2 z / (2 * (1:ℝ)) = ∑ i : Fin 2, -((z i)^2) / 2 by
    simp [r2, Fin.sum_univ_two]
    ring]
  rw [Real.exp_sum]
  simp only [mul_one]
  rw [show (Real.sqrt (Real.pi * (2:ℝ)))⁻¹ ^ 2 =
      ∏ i : Fin 2, (Real.sqrt (2 * Real.pi))⁻¹ by
    simp only [Fin.prod_univ_two]
    rw [show Real.pi * (2:ℝ) = 2 * Real.pi by ring]
    ring]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  norm_num [mul_assoc, mul_left_comm, mul_comm]

lemma one_dim_gaussian_fourier_density (t : ℝ) :
    (∫ x : ℝ, gaussianPDFReal 0 1 x * Complex.exp (t * x * Complex.I)) =
      charFun (gaussianReal 0 1) t := by
  rw [charFun_apply, gaussianReal_of_var_ne_zero 0 (by norm_num)]
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF]
  congr 1
  funext x
  calc
    ↑(gaussianPDFReal 0 1 x) * Complex.exp (t * x * Complex.I) =
        (gaussianPDFReal 0 1 x) • Complex.exp (Complex.I * ⟪x, t⟫) := by
      rw [RCLike.real_smul_eq_coe_mul]
      congr 1
      congr 1
      rw [Real.inner_apply]
      push_cast
      norm_cast
      ring
    _ = (gaussianPDFReal 0 1 x) • Complex.exp (⟪x, t⟫ * Complex.I) := by
      rw [mul_comm Complex.I]

def coordinateCharFun (μ : Measure Point2) (k : Point2) : ℂ :=
  charFun (μ.map (WithLp.toLp 2)) (WithLp.toLp 2 k)

lemma coordinateCharFun_eq_integral (μ : Measure Point2) (k : Point2) :
    coordinateCharFun μ k = ∫ z, Complex.exp (Complex.I * (AngleLaw28.phase k z : ℂ)) ∂μ := by
  unfold coordinateCharFun
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [PiLp.inner_apply, AngleLaw28.phase, mul_comm]

lemma gauss_one_coordinateCharFun (k : Point2) :
    coordinateCharFun (densityMeasure (gauss (d := 2) 1)) k =
      Complex.exp ((-(∑ i : Fin 2, k i ^ 2) / 2 : ℝ) : ℂ) := by
  rw [coordinateCharFun_eq_integral, densityMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((smooth_gauss (d := 2) 1).continuous.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hden (z : Point2) : (ENNReal.ofReal (gauss (d := 2) 1 z)).toReal =
      gauss (d := 2) 1 z := ENNReal.toReal_ofReal (gauss_pos z (by norm_num)).le
  simp_rw [hden]
  have hterm (z : Point2) :
      gauss (d := 2) 1 z • Complex.exp (Complex.I * (AngleLaw28.phase k z : ℂ)) =
        ∏ i : Fin 2, gaussianPDFReal 0 1 (z i) *
          Complex.exp ((k i * z i) * Complex.I) := by
    rw [gauss_one_factorization, RCLike.real_smul_eq_coe_mul]
    push_cast
    have hp : Complex.I * (AngleLaw28.phase k z : ℂ) =
        ∑ i : Fin 2, ((k i * z i : ℝ) : ℂ) * Complex.I := by
      simp [AngleLaw28.phase, Fin.sum_univ_two]
      ring
    rw [hp, Complex.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    congr 1
    rw [Complex.ofReal_mul]
  calc
    (∫ z : Point2, gauss (d := 2) 1 z •
        Complex.exp (Complex.I * (AngleLaw28.phase k z : ℂ))) =
        ∫ z : Point2, ∏ i : Fin 2, gaussianPDFReal 0 1 (z i) *
          Complex.exp ((k i * z i) * Complex.I) := by
            apply integral_congr_ae
            filter_upwards [] with z
            exact hterm z
    _ = ∏ i : Fin 2,
        ∫ x : ℝ, gaussianPDFReal 0 1 x * Complex.exp ((k i * x) * Complex.I) := by
          exact integral_fintype_prod_volume_eq_prod
            (fun i : Fin 2 => fun x : ℝ =>
              gaussianPDFReal 0 1 x * Complex.exp ((k i * x) * Complex.I))
    _ = ∏ i : Fin 2, charFun (gaussianReal 0 1) (k i) := by
          simp_rw [one_dim_gaussian_fourier_density]
    _ = (Real.exp (-1/2 * ∑ i : Fin 2, k i ^ 2) : ℂ) := by
          simpa using charFun_gaussian_product (v := 1) (by norm_num) k
    _ = Complex.exp ((-(∑ i : Fin 2, k i ^ 2) / 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]
          congr 1
          ring

/-- Fourier transform of a density measure, written as a Lebesgue integral.
The density is only assumed measurable and nonnegative; no moment bound is
used. -/
lemma density_coordinateCharFun_eq_volume (ρ : Point2 → ℝ)
    (hρ : Measurable ρ) (hρ_nonneg : ∀ x, 0 ≤ ρ x) (k : Point2) :
    coordinateCharFun (densityMeasure ρ) k =
      ∫ x, (ρ x : ℂ) * Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ)) := by
  rw [coordinateCharFun_eq_integral, densityMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (hρ.ennreal_ofReal) (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (hρ_nonneg x)]
  rfl

/-- Pull a frequency back through an invertible linear Gaussian factor. -/
def affineFrequency (L : Point2 ≃L[ℝ] Point2) (k : Point2) : Point2 :=
  fun i => dot2 (L (Landau.Velocity.e i)) k

lemma exp_I_mul_ofReal (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) = (Real.cos r : ℂ) + Complex.I * (Real.sin r : ℂ) := by
  rw [show Complex.I * (r : ℂ) = (r : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp [mul_comm]

lemma phase_affineFrequency (L : Point2 ≃L[ℝ] Point2) (k z : Point2) :
    AngleLaw28.phase k (L z) = AngleLaw28.phase (affineFrequency L k) z := by
  have hexp := Landau.Velocity.expand_linear L.toLinearEquiv.toLinearMap z
  have hLz : L z = ∑ i : Fin 2, z i • L (Landau.Velocity.e i) := by
    change L.toLinearEquiv.toLinearMap z = _
    exact hexp.symm
  unfold AngleLaw28.phase affineFrequency dot2
  rw [hLz]
  simp [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

/-- Fourier transform of an affine standard Gaussian.  This is an exact
change-of-variables identity and does not assume any moment condition. -/
theorem affineGaussian_density_coordinateCharFun
    (L : Point2 ≃L[ℝ] Point2) (Y k : Point2) :
    coordinateCharFun (densityMeasure (AngleMix.affineGaussianDensity L Y)) k =
      Complex.exp (Complex.I * (AngleLaw28.phase k Y : ℂ)) *
        coordinateCharFun (densityMeasure (gauss (d := 2) 1))
          (affineFrequency L k) := by
  have hρ : Measurable (AngleMix.affineGaussianDensity L Y) :=
    (AngleMix.affineGaussianDensity_smooth L Y).continuous.measurable
  have hρ_nonneg (x : Point2) : 0 ≤ AngleMix.affineGaussianDensity L Y x :=
    (AngleMix.affineGaussianDensity_pos L Y x).le
  rw [density_coordinateCharFun_eq_volume _ hρ hρ_nonneg]
  let fR : Point2 → ℝ := fun x => Real.cos (AngleLaw28.phase k x)
  let fI : Point2 → ℝ := fun x => Real.sin (AngleLaw28.phase k x)
  let gR : Point2 → ℝ := fun z => Real.cos (AngleLaw28.phase k (Y + L z))
  let gI : Point2 → ℝ := fun z => Real.sin (AngleLaw28.phase k (Y + L z))
  have hcos := AngleMix.integral_affineGaussianDensity_mul L Y fR
  have hsin := AngleMix.integral_affineGaussianDensity_mul L Y fI
  have hcos' : (∫ x, AngleMix.affineGaussianDensity L Y x * fR x) =
      ∫ z, gauss (d := 2) 1 z * gR z := by
    simpa [fR, gR] using hcos
  have hsin' : (∫ x, AngleMix.affineGaussianDensity L Y x * fI x) =
      ∫ z, gauss (d := 2) 1 z * gI z := by
    simpa [fI, gI] using hsin
  have hL : ∀ z, AngleLaw28.phase k (Y + L z) =
      AngleLaw28.phase k Y + AngleLaw28.phase (affineFrequency L k) z := by
    intro z
    calc
      AngleLaw28.phase k (Y + L z) =
          AngleLaw28.phase k Y + AngleLaw28.phase k (L z) := by
            simp [AngleLaw28.phase]
            ring
      _ = AngleLaw28.phase k Y + AngleLaw28.phase (affineFrequency L k) z := by
            rw [phase_affineFrequency]
  have hcomplex :
      (∫ x, (AngleMix.affineGaussianDensity L Y x : ℂ) *
        Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))) =
      (∫ z, (gauss (d := 2) 1 z : ℂ) *
        Complex.exp (Complex.I * (AngleLaw28.phase k (Y + L z) : ℂ))) := by
    have hD : Integrable (AngleMix.affineGaussianDensity L Y) := by
      have hi := ScoreMom28.affineGaussianDensity_mul_integrable L Y (fun _ => 1)
        (by simpa using integrable_gauss (d := 2) zero_lt_one)
      simpa using hi
    have hDexp : Measurable (fun x : Point2 =>
        Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))) := by
      exact Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (by
          unfold AngleLaw28.phase
          fun_prop)))
    have hGexp : Measurable (fun z : Space 2 =>
        Complex.exp (Complex.I * (AngleLaw28.phase k (Y + L z) : ℂ))) := by
      exact Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (by
          unfold AngleLaw28.phase
          fun_prop)))
    have hDint : Integrable (fun x : Point2 =>
        (AngleMix.affineGaussianDensity L Y x : ℂ) *
          Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))) := by
      have hb : ∀ᵐ x ∂volume,
          ‖Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))‖ ≤ 1 :=
        Filter.Eventually.of_forall fun x => by
          rw [Complex.norm_exp]
          simp
      exact (hD.ofReal.bdd_mul hDexp.aestronglyMeasurable hb).congr
        (Filter.Eventually.of_forall fun x => by
          dsimp
          exact mul_comm _ _)
    have hGint : Integrable (fun z : Space 2 =>
        (gauss (d := 2) 1 z : ℂ) *
          Complex.exp (Complex.I * (AngleLaw28.phase k (Y + L z) : ℂ))) := by
      have hb : ∀ᵐ z ∂volume,
          ‖Complex.exp (Complex.I * (AngleLaw28.phase k (Y + L z) : ℂ))‖ ≤ 1 :=
        Filter.Eventually.of_forall fun z => by
          rw [Complex.norm_exp]
          simp
      exact ((integrable_gauss (d := 2) zero_lt_one).ofReal.bdd_mul
        hGexp.aestronglyMeasurable hb).congr
          (Filter.Eventually.of_forall fun z => by
            dsimp
            exact mul_comm _ _)
    apply Complex.ext
    · change RCLike.re (∫ x, (AngleMix.affineGaussianDensity L Y x : ℂ) *
          Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))) =
        RCLike.re (∫ z, (gauss (d := 2) 1 z : ℂ) *
          Complex.exp (Complex.I * (AngleLaw28.phase k (Y + L z) : ℂ)))
      rw [← integral_re hDint, ← integral_re hGint]
      calc
        (∫ x, Complex.re ((AngleMix.affineGaussianDensity L Y x : ℂ) *
            Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ)))) =
            ∫ x, AngleMix.affineGaussianDensity L Y x * fR x := by
              apply integral_congr_ae
              filter_upwards [] with x
              rw [exp_I_mul_ofReal]
              simp only [fR, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
                Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
                sub_zero, mul_zero, add_zero]
        _ = ∫ z, gauss (d := 2) 1 z * gR z := hcos'
        _ = ∫ z, Complex.re ((gauss (d := 2) 1 z : ℂ) *
            Complex.exp (Complex.I * (AngleLaw28.phase k (Y + L z) : ℂ))) := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [exp_I_mul_ofReal]
              simp only [gR, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
                Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
                sub_zero, mul_zero, add_zero]
    · change RCLike.im (∫ x, (AngleMix.affineGaussianDensity L Y x : ℂ) *
          Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ))) =
        RCLike.im (∫ z, (gauss (d := 2) 1 z : ℂ) *
          Complex.exp (Complex.I * (AngleLaw28.phase k (Y + L z) : ℂ)))
      rw [← integral_im hDint, ← integral_im hGint]
      calc
        (∫ x, Complex.im ((AngleMix.affineGaussianDensity L Y x : ℂ) *
            Complex.exp (Complex.I * (AngleLaw28.phase k x : ℂ)))) =
            ∫ x, AngleMix.affineGaussianDensity L Y x * fI x := by
              apply integral_congr_ae
              filter_upwards [] with x
              rw [exp_I_mul_ofReal]
              simp only [fI, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
                mul_zero, add_zero]
              ring
        _ = ∫ z, gauss (d := 2) 1 z * gI z := hsin'
        _ = ∫ z, Complex.im ((gauss (d := 2) 1 z : ℂ) *
            Complex.exp (Complex.I * (AngleLaw28.phase k (Y + L z) : ℂ))) := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [exp_I_mul_ofReal]
              simp only [gI, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
                mul_zero, add_zero]
              ring
  rw [hcomplex]
  have hphase (z : Space 2) :
      Complex.exp (Complex.I * (AngleLaw28.phase k (Y + L z) : ℂ)) =
        Complex.exp (Complex.I * (AngleLaw28.phase k Y : ℂ)) *
          Complex.exp (Complex.I * (AngleLaw28.phase (affineFrequency L k) z : ℂ)) := by
    rw [hL z, Complex.ofReal_add, mul_add, Complex.exp_add]
  calc
    (∫ z, (gauss (d := 2) 1 z : ℂ) *
        Complex.exp (Complex.I * (AngleLaw28.phase k (Y + L z) : ℂ))) =
      ∫ z, Complex.exp (Complex.I * (AngleLaw28.phase k Y : ℂ)) *
        ((gauss (d := 2) 1 z : ℂ) *
          Complex.exp (Complex.I * (AngleLaw28.phase (affineFrequency L k) z : ℂ))) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [hphase z]
        ring
    _ = Complex.exp (Complex.I * (AngleLaw28.phase k Y : ℂ)) *
        ∫ z, (gauss (d := 2) 1 z : ℂ) *
          Complex.exp (Complex.I * (AngleLaw28.phase (affineFrequency L k) z : ℂ)) :=
        integral_const_mul _ _
    _ = Complex.exp (Complex.I * (AngleLaw28.phase k Y : ℂ)) *
        coordinateCharFun (densityMeasure (gauss (d := 2) 1)) (affineFrequency L k) := by
        exact congrArg (fun c : ℂ => Complex.exp (Complex.I *
          (AngleLaw28.phase k Y : ℂ)) * c)
          ((density_coordinateCharFun_eq_volume
          (gauss (d := 2) 1) (smooth_gauss (d := 2) 1).continuous.measurable
          (fun x => (gauss_pos x zero_lt_one).le) (affineFrequency L k)).symm)

lemma Pos.factor_frequency_form {P : Arc.Sym} (hp : P.Pos) (k : Point2) :
    ∑ i : Fin 2, (affineFrequency P.factor k i)^2 =
      P.form (k 0) (k 1) := by
  have ha : 0 < P.a := hp.1
  have hd : 0 < P.det := hp.2
  have hs : 0 < Real.sqrt P.a := Real.sqrt_pos.mpr ha
  have h0 : affineFrequency P.factor k 0 =
      Real.sqrt P.a * k 0 + P.b / Real.sqrt P.a * k 1 := by
    unfold affineFrequency
    rw [hp.factor_apply]
    unfold dot2 Arc.Sym.lowerMap
    simp [Landau.Velocity.e, Fin.sum_univ_two]
  have h1 : affineFrequency P.factor k 1 =
      Real.sqrt P.det / Real.sqrt P.a * k 1 := by
    unfold affineFrequency
    rw [hp.factor_apply]
    unfold dot2 Arc.Sym.lowerMap
    simp [Landau.Velocity.e, Fin.sum_univ_two]
  rw [Fin.sum_univ_two, h0, h1]
  field_simp [hs.ne']
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hd.le]
  unfold Arc.Sym.form Arc.Sym.det
  ring

/-- Characteristic function of a positive definite covariance Gaussian. -/
theorem Pos.normal_coordinateCharFun {P : Arc.Sym} (hp : P.Pos)
    (Y k : Point2) :
    coordinateCharFun (densityMeasure (P.normal Y)) k =
      Complex.exp (Complex.I * (AngleLaw28.phase k Y : ℂ)) *
        Complex.exp (((-P.form (k 0) (k 1) / 2 : ℝ) : ℂ)) := by
  have hd : P.normal Y = AngleMix.affineGaussianDensity P.factor Y := by
    funext X
    exact (hp.density_eq Y X).symm
  rw [hd]
  rw [affineGaussian_density_coordinateCharFun]
  rw [gauss_one_coordinateCharFun]
  congr 1
  rw [Pos.factor_frequency_form hp k]

lemma coordinateCharFun_tendsto_pairing
    (μs : ℕ → Measure Point2) (μlim : Measure Point2)
    (hμs : ∀ n, IsProbabilityMeasure (μs n)) (hμlim : IsProbabilityMeasure μlim)
    (hcf : ∀ k : Point2,
      Tendsto (fun n => coordinateCharFun (μs n) k) atTop
        (𝓝 (coordinateCharFun μlim k)))
    (φ : Point2 → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (μs n) φ) atTop (𝓝 (pairing μlim φ)) := by
  let E := WithLp 2 Point2
  let P : ℕ → ProbabilityMeasure E := fun n =>
    ⟨(μs n).map (WithLp.toLp 2), by infer_instance⟩
  let Plim : ProbabilityMeasure E :=
    ⟨μlim.map (WithLp.toLp 2), by infer_instance⟩
  have hweak : Tendsto P atTop (𝓝 Plim) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    simpa [P, Plim, coordinateCharFun] using hcf (WithLp.ofLp t)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hweak
  let f : E →ᵇ ℝ := ofCompactSupport
    (fun z : E => φ (WithLp.ofLp z)) (hφ.comp (PiLp.continuous_ofLp 2 _))
    (hc.comp_homeomorph (PiLp.homeomorph 2 _))
  have hp (μ : Measure Point2) :
      (∫ z : E, f z ∂(μ.map (WithLp.toLp 2))) = pairing μ φ := by
    rw [pairing]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp [f, ofCompactSupport]
  have hh := hweak f
  simpa only [P, Plim, ProbabilityMeasure.coe_mk, hp] using hh

end ScoreLaw28
end
end Landau.Sharp
