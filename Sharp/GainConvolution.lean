module
public import Sharp.LineLaw
public import Sharp.LineSemigroup
public import Sharp.ShiftAverage

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open ProbabilityTheory

private theorem line_conv_basic {f : ℝ → ℝ} {L : ℝ}
    (hm : Measurable f) (hr : ∀ x, 0 ≤ f x ∧ f x ≤ L)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    lineLaw (shiftNoise P f) = P ∗ lineLaw f := by
  let F := fun x => ENNReal.ofReal (f x)
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp hm
  have hshift (z : ℝ) : ENNReal.ofReal (shiftNoise P f z) = ∫⁻ x, F (z-x) ∂P := by
    have hI : Integrable (fun x => f (z-x)) P := by
      refine (integrable_const L).mono' (hm.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hr _).1]
      exact hr _ |>.2
    exact ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun x => (hr _).1)
  have hsm : Measurable (fun z => ENNReal.ofReal (shiftNoise P f z)) := by
    simp_rw [hshift]
    exact (hFm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lineLaw, lineLaw,
    lintegral_withDensity_eq_lintegral_mul _ hsm hg,
    Measure.lintegral_conv hg]
  simp only [Pi.mul_apply, hshift]
  have hmul (z : ℝ) : (∫⁻ x, F (z-x) ∂P)*g z =
      ∫⁻ x, F (z-x)*g z ∂P :=
    (lintegral_mul_const _ (hFm.comp (measurable_const.sub measurable_id))).symm
  simp_rw [hmul]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    erw [lintegral_withDensity_eq_lintegral_mul (g := fun y => g (x+y))
      volume hFm (hg.comp (measurable_const.add measurable_id)),
      ← lintegral_sub_right_eq_self
        (fun y => (F * fun y => g (x+y)) y) x]
    simp
  · exact ((hFm.comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_fst)).aemeasurable

private theorem lineLaw_eq_ae {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hfg : lineLaw f = lineLaw g) (hprob : IsProbabilityMeasure (lineLaw f)) :
    f =ᵐ[volume] g := by
  have hfi : (∫⁻ x, ENNReal.ofReal (f x) ∂volume) ≠ ∞ := by
    have hu := hprob.measure_univ
    have heq : (∫⁻ x, ENNReal.ofReal (f x) ∂volume) = (lineLaw f) Set.univ := by
      simp [lineLaw]
    rw [heq, hu]
    norm_num
  change volume.withDensity (fun x => ENNReal.ofReal (f x)) =
    volume.withDensity (fun x => ENNReal.ofReal (g x)) at hfg
  have ha := (withDensity_eq_iff
    (ENNReal.measurable_ofReal.comp hf).aemeasurable
    (ENNReal.measurable_ofReal.comp hg).aemeasurable hfi).mp hfg
  filter_upwards [ha] with x hx
  change ENNReal.ofReal (f x) = ENNReal.ofReal (g x) at hx
  simpa [ENNReal.toReal_ofReal (hfn x), ENNReal.toReal_ofReal (hgn x)] using
    congrArg ENNReal.toReal hx

theorem gain_convolution (P : Measure ℝ) [IsProbabilityMeasure P]
    {c h : ℝ≥0} (hc : c ≠ 0) :
    shiftNoise (gaussianReal 0 h) (shiftNoise P (gaussianPDFReal 0 c)) =ᵐ[volume]
      shiftNoise P (gaussianPDFReal 0 (c+h)) := by
  let f := shiftNoise P (gaussianPDFReal 0 c)
  have hgauss := gaussian_smoothing hc
  have hbound : ∀ x, ‖gaussianPDFReal 0 c x‖ ≤ (Real.sqrt (2*Real.pi*c))⁻¹ := by
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (hgauss.range x).1]
    exact (hgauss.range x).2
  obtain ⟨hfm,hfb⟩ := noise_regular P hgauss.measurable hbound
  have hinner : lineLaw f = P ∗ gaussianReal 0 c := gaussian_conv hc P
  have hfnonneg (x : ℝ) : 0 ≤ f x :=
    integral_nonneg fun y => (hgauss.range _).1.le
  have hpos (x : ℝ) : 0 ≤ f x ∧ f x ≤ (Real.sqrt (2*Real.pi*c))⁻¹ := by
    constructor
    · exact hfnonneg x
    · have hb := hfb x
      rw [Real.norm_eq_abs, abs_of_nonneg (hfnonneg x)] at hb
      exact hb
  have hleft : lineLaw (shiftNoise (gaussianReal 0 h) f) =
      gaussianReal 0 h ∗ lineLaw f := by
    exact line_conv_basic hfm hpos (gaussianReal 0 h)
  have hsumpos : c+h ≠ 0 := by
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hc) (le_add_right le_rfl))
  have hright : lineLaw (shiftNoise P (gaussianPDFReal 0 (c+h))) =
      P ∗ gaussianReal 0 (c+h) := gaussian_conv hsumpos P
  have hmeasure : lineLaw (shiftNoise (gaussianReal 0 h) f) =
      lineLaw (shiftNoise P (gaussianPDFReal 0 (c+h))) := by
    rw [hleft, hinner]
    calc
      gaussianReal 0 h ∗ (P ∗ gaussianReal 0 c) =
          (gaussianReal 0 h ∗ P) ∗ gaussianReal 0 c :=
            (Measure.conv_assoc (gaussianReal 0 h) P (gaussianReal 0 c)).symm
      _ = (P ∗ gaussianReal 0 h) ∗ gaussianReal 0 c := by
            rw [Measure.conv_comm (gaussianReal 0 h) P]
      _ = P ∗ (gaussianReal 0 h ∗ gaussianReal 0 c) :=
            Measure.conv_assoc P (gaussianReal 0 h) (gaussianReal 0 c)
      _ = P ∗ gaussianReal 0 (c+h) := by
            rw [gaussianReal_conv_gaussianReal]
            simp [add_comm]
      _ = lineLaw (shiftNoise P (gaussianPDFReal 0 (c+h))) := hright.symm
  have hprob : IsProbabilityMeasure
      (lineLaw (shiftNoise (gaussianReal 0 h) f)) := by
    rw [hmeasure]
    rw [hright]
    infer_instance
  have houter := (noise_regular (gaussianReal 0 h) hfm hfb).1
  have houter_nonneg : ∀ x, 0 ≤ shiftNoise (gaussianReal 0 h) f x := by
    intro x
    exact integral_nonneg fun y => integral_nonneg fun z => (hgauss.range _).1.le
  have hrightSmooth := gaussian_smoothing hsumpos
  have hrightBound : ∀ x, ‖gaussianPDFReal 0 (c+h) x‖ ≤
      (Real.sqrt (2*Real.pi*(c+h)))⁻¹ := by
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (hrightSmooth.range x).1]
    exact (hrightSmooth.range x).2
  have hrightMeas := (noise_regular P hrightSmooth.measurable hrightBound).1
  have hright_nonneg : ∀ x, 0 ≤ shiftNoise P (gaussianPDFReal 0 (c+h)) x := by
    intro x
    exact integral_nonneg fun y => (hrightSmooth.range _).1.le
  exact lineLaw_eq_ae houter hrightMeas houter_nonneg hright_nonneg hmeasure hprob

theorem gain_gaussian {c h : ℝ≥0} (hc : c ≠ 0) :
    shiftNoise (gaussianReal 0 h) (gaussianPDFReal 0 c) =ᵐ[volume]
      gaussianPDFReal 0 (c+h) := by
  let P : Measure ℝ := Measure.dirac 0
  have hP : IsProbabilityMeasure P := by infer_instance
  have h := gain_convolution (P := P) (c := c) (h := h) hc
  have hdirac (f : ℝ → ℝ) (x : ℝ) : shiftNoise P f x = f x := by
    simp [shiftNoise, P]
  have hD (f : ℝ → ℝ) : shiftNoise P f = f := funext (hdirac f)
  rw [hD, hD] at h
  exact h

end
end Landau.Sharp
