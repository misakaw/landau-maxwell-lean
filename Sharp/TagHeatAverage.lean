module
public import Sharp.TagHeatDerivative27
public import Sharp.TagHeatRotate27
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

variable {φ : Space d → ℝ}

theorem tag_heat_sample_general [NeZero d] (μ : Measure (Space d)) (δ : ℝ)
    (hμ : Standard μ) (hd : 2 ≤ d)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ i, δ ≤ diffusivity μ i) (z₀ z : Space d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s => pairing (tagResidualCurve μ δ z₀ s)
        (fun x => φ (x + Real.sqrt (bandClock d δ s) • z)))
      (pairing (tagResidualCurve μ δ z₀ t) (fun x =>
        Landau.Velocity.backward (tagResidual μ δ t)
          (fun y => φ (y + Real.sqrt (bandClock d δ t) • z)) x +
        ∑ i, (deriv (bandClock d δ) t /
          (2 * Real.sqrt (bandClock d δ t)) * z i) *
            D i φ (x + Real.sqrt (bandClock d δ t) • z))) t := by
  have hlin : LinearLaw (tagResidual μ δ) (tagResidualCurve μ δ z₀) :=
    tagResidualSystem_linear_solution hμ hd hδ0 hδ z₀
  have hbpos : 0 < bandClock d δ t := bandClock_pos_of_pos hd hδ0 hδ1 ht
  have hbderiv := bandClock_hasDerivAt hd (δ := δ) t
  have hroot : HasDerivAt (fun s => Real.sqrt (bandClock d δ s))
      (deriv (bandClock d δ) t / (2 * Real.sqrt (bandClock d δ t))) t := by
    simpa only [← hbderiv.deriv] using hbderiv.sqrt hbpos.ne'
  have hw : HasDerivAt
      (fun s => Real.sqrt (bandClock d δ s) • z)
      ((deriv (bandClock d δ) t / (2 * Real.sqrt (bandClock d δ t))) • z) t :=
    hroot.smul_const z
  exact tag_moving_translate_deriv hlin (tagResidual_cont μ δ) hφ hc hw ht


theorem tag_width_average (hb : 0 < b) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y M : Space d) (a : ℝ) :
    Mean volume (∫ z : Space d, gauss 1 z * Landau.Velocity.backward (fun i => M i+b+a/2) φ
      (y+Real.sqrt b • z))
      (fun z : Space d => gauss 1 z * (Landau.Velocity.backward M (fun u => φ (u+Real.sqrt b • z)) y +
        ∑ i, (a/(2*Real.sqrt b)*z i)*D i φ (y+Real.sqrt b • z))) := by
  have hr := Real.sqrt_pos.mpr hb
  have h₁ := tag_heat_rotate_mean hb hφ hc y M
  have h₂ (i : Fin d) : Mean volume
      (∫ z : Space d, gauss 1 z * (a/2*D i (D i φ) (y+Real.sqrt b • z)))
      (fun z : Space d => gauss 1 z * ((a/(2*Real.sqrt b)*z i)*D i φ
        (y+Real.sqrt b • z))) := by
    have hi := mean_gaussPair 1
      (show Continuous (fun z => D i (D i φ) (y+Real.sqrt b • z)) from
        (smooth_D i (smooth_D i hφ)).continuous.comp (by fun_prop))
      (tag_gauss_compact ((hc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i)) y hr.ne')
    have hj := (hi.scale (a/2)).add ((tag_mean_cart_error hb hφ hc y i).scale (a/(2*b)))
    rw [mul_zero,add_zero] at hj
    apply (hj.change_value ?_).congr
    · intro z
      unfold tagCartError
      generalize gauss 1 z = u
      generalize D i φ (y+Real.sqrt b • z) = f
      generalize D i (D i φ) (y+Real.sqrt b • z) = g
      field_simp
      linear_combination a*u*z i*f * Real.sq_sqrt hb.le
    · unfold gaussPair
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by dsimp;ring)
  have h₃ := h₁.add (Mean.univ h₂)
  have hh : ∀ i, Integrable (fun z : Space d => gauss 1 z *
      (a/2*D i (D i φ) (y+Real.sqrt b • z))) volume := by
    intro i
    have hc' := tag_gauss_compact ((hc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i)) y hr.ne'
    have hg : Continuous (fun z => D i (D i φ) (y+Real.sqrt b • z)) :=
      (smooth_D i (smooth_D i hφ)).continuous.comp (by fun_prop)
    exact ((smooth_gauss 1).continuous.mul (continuous_const.mul hg)).integrable_of_hasCompactSupport
      (hc'.mul_left.mul_left)
  have hf : Integrable (fun z : Space d => gauss 1 z *
      Landau.Velocity.backward (fun i => M i+b) φ (y+Real.sqrt b • z)) volume :=
    (mean_gaussPair 1 ((smooth_backward _ hφ).continuous.comp (by fun_prop))
      (tag_gauss_compact (compact_backward _ hc) y hr.ne')).integrable
  refine (h₃.change_value ?_).congr (fun z => ?_)
  · rw [← integral_finsetSum _ (fun i _ => hh i),← integral_add hf
      (integrable_finsetSum _ (fun i _ => hh i))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [backward_decompose (fun i => M i+b),backward_decompose (fun i => M i+b+a/2)]
    simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  simp only [Finset.mul_sum,mul_add]

theorem tag_heat_average (hd : 2 ≤ d) (μ : Measure (Space d)) (δ t : ℝ)
    (hb : 0 < bandClock d δ t) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (y : Space d) :
    (∫ z : Space d, gauss 1 z * (Landau.Velocity.backward (tagResidual μ δ t)
      (fun u => φ (u+Real.sqrt (bandClock d δ t) • z)) y +
        ∑ i, (deriv (bandClock d δ) t / (2*Real.sqrt (bandClock d δ t))*z i)*
          D i φ (y+Real.sqrt (bandClock d δ t) • z))) =
    ∫ z : Space d, gauss 1 z * Landau.Velocity.backward (prescribed μ t) φ
      (y+Real.sqrt (bandClock d δ t) • z) := by
  have he := tagHeat_coeff hd μ δ t
  simp only [smoothedCoeff,one_pow,one_mul] at he
  rw [← he]
  exact (tag_width_average hb hφ hc y _ _).value

#print axioms tag_heat_sample_general
#print axioms tag_heat_average

end
end Landau.Sharp
