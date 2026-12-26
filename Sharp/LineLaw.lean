module
public import Sharp.GaussianSmoothing
public import Sharp.SpectralFamily
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped NNReal
open ProbabilityTheory

def lineLaw (p : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (p x))

theorem line_conv {f : ℝ → ℝ} {L : ℝ} (hf : SmoothNoise f L)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    lineLaw (shiftNoise P f) = P ∗ lineLaw f := by
  let F := fun x => ENNReal.ofReal (f x)
  have hm : Measurable F := ENNReal.measurable_ofReal.comp hf.measurable
  have ha : ∀ z : ℝ, ENNReal.ofReal (shiftNoise P f z) = ∫⁻ x, F (z-x) ∂P := by
    intro z
    have hi : Integrable (fun x => f (z-x)) P := by
      refine (integrable_const L).mono' (hf.measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hf.range _).1]
      exact (hf.range _).2
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hf.range _).1.le)
  have hm' : Measurable (fun z => ENNReal.ofReal (shiftNoise P f z)) := by
    simp_rw [ha]
    exact (hm.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lineLaw, lineLaw, lintegral_withDensity_eq_lintegral_mul _ hm' hg,
    Measure.lintegral_conv hg]
  simp only [Pi.mul_apply, ha]
  have he : ∀ z : ℝ, (∫⁻ x, F (z-x) ∂P) * g z = ∫⁻ x, F (z-x) * g z ∂P :=
    fun z => (lintegral_mul_const _ (hm.comp (measurable_const.sub measurable_id))).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    erw [lintegral_withDensity_eq_lintegral_mul (g := fun y => g (x+y)) volume hm (hg.comp (measurable_const.add measurable_id)),
      ← lintegral_sub_right_eq_self (fun y => (F * fun y => g (x+y)) y) x]
    simp
  · exact ((hm.comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_fst)).aemeasurable

theorem gaussian_conv {c : ℝ≥0} (hc : c ≠ 0) (P : Measure ℝ) [IsProbabilityMeasure P] :
    lineLaw (shiftNoise P (gaussianPDFReal 0 c)) = P ∗ gaussianReal 0 c := by
  rw [line_conv (gaussian_smoothing hc), gaussianReal_of_var_ne_zero _ hc]
  rfl


end
end Landau.Sharp
