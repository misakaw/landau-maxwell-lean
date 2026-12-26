module
public import Sharp.LineLaw
public import Sharp.MixMoment
public import Sharp.PinEnergy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem gain_moment {P : Measure ℝ} [IsProbabilityMeasure P] {c : ℝ≥0}
    (hc : c ≠ 0) (hp : Integrable (fun x => x^2) P) :
    (∫ z, z^2 * shiftNoise P (gaussianPDFReal 0 c) z) =
      (c : ℝ) + (∫ x, x^2 ∂P) := by
  let f := gaussianPDFReal 0 c
  let p := shiftNoise P f
  let G := gaussianReal 0 c
  have hf := gaussian_smoothing hc
  have hshift := (shifted_second hf hp).1
  have hpos : ∀ z, 0 ≤ p z := by
    intro z
    exact integral_nonneg (fun x => (hf.range (z-x)).1.le)
  have hn (z : ℝ) : ‖f z‖ ≤ (Real.sqrt (2 * Real.pi * c))⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (hf.range z).1]
    exact (hf.range z).2
  have hmeas : Measurable p := (noise_regular P hf.measurable hn).1
  have hline : Integrable (fun z => z^2) (lineLaw p) := by
    rw [lineLaw, integrable_withDensity_iff_integrable_smul' (hmeas.ennreal_ofReal)
      (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    apply hshift.congr
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (hpos z), smul_eq_mul]
    ring
  have hconv : Integrable (fun z : ℝ => z^2) (P ∗ G) := by
    have htmp : Integrable (fun z : ℝ => z^2)
        (lineLaw (shiftNoise P (gaussianPDFReal 0 c))) := by
      simpa [p, f] using hline
    rw [gaussian_conv hc P] at htmp
    simpa [G] using htmp
  have hmem : MemLp id 2 G := by simpa [G] using memLp_id_gaussianReal' 2 (by norm_num)
  have hmean : (∫ y, y ∂G) = 0 := by simp [G, integral_id_gaussianReal]
  have hvar : cov[id,id;G] = c := by
    rw [covariance_self hmem.aemeasurable, variance_id_gaussianReal]
  have hinner : ∀ x, (∫ y, (x+y)^2 ∂G) = x^2 + c := by
    intro x
    have he := shifted_square hmem hmean x 1
    simpa [hvar] using he.2
  have hleft : (∫ z, z^2 * p z) = ∫ z, z^2 ∂(P ∗ G) := by
    calc
      (∫ z, z^2 * p z) = ∫ z, z^2 ∂(lineLaw p) := by
        rw [lineLaw, integral_withDensity_eq_integral_toReal_smul (hmeas.ennreal_ofReal)
          (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        filter_upwards with z
        rw [ENNReal.toReal_ofReal (hpos z), smul_eq_mul]
        ring
      _ = ∫ z, z^2 ∂(P ∗ G) := by simpa [p, G] using congrArg (fun μ : Measure ℝ => ∫ z, z^2 ∂μ) (gaussian_conv hc P)
  rw [hleft, integral_conv hconv]
  simp_rw [hinner]
  rw [integral_add hp (integrable_const _)]
  simp [integral_const]
  ring

end
end Landau.Sharp
