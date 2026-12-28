module
public import Sharp.MomentLaw28Radial
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MomentLaw28

def capSlope (R s : ℝ) : ℝ := Real.smoothTransition (2-s/R)

def radialCap (R s : ℝ) : ℝ := ∫ u in (0:ℝ)..s, capSlope R u

theorem capSlope_smooth (R : ℝ) : ContDiff ℝ ∞ (capSlope R) := by
  unfold capSlope
  fun_prop

theorem capSlope_cont (R : ℝ) : Continuous (capSlope R) :=
  (capSlope_smooth R).continuous

theorem radialCap_hasDerivAt (R s : ℝ) :
    HasDerivAt (radialCap R) (capSlope R s) s := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (capSlope_cont R).intervalIntegrable 0 s
  · exact (capSlope_cont R).stronglyMeasurableAtFilter volume (𝓝 s)
  · exact (capSlope_cont R).continuousAt

theorem radialCap_smooth (R : ℝ) : ContDiff ℝ ∞ (radialCap R) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (radialCap_hasDerivAt R s).differentiableAt, ?_⟩
  have he : deriv (radialCap R) = capSlope R := by
    funext s
    exact (radialCap_hasDerivAt R s).deriv
  rw [he]
  exact capSlope_smooth R

theorem capSlope_bounds (R s : ℝ) : 0 ≤ capSlope R s ∧ capSlope R s ≤ 1 := by
  exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem capSlope_eq_one {R s : ℝ} (hR : 0 < R) (hs : s ≤ R) :
    capSlope R s = 1 := by
  change Real.smoothTransition (2-s/R) = 1
  apply Real.smoothTransition.one_of_one_le
  have hdiv : s/R ≤ 1 := (div_le_one hR).2 hs
  linarith

theorem capSlope_eq_zero {R s : ℝ} (hR : 0 < R) (hs : 2*R ≤ s) :
    capSlope R s = 0 := by
  change Real.smoothTransition (2-s/R) = 0
  apply Real.smoothTransition.zero_of_nonpos
  have hdiv : 2 ≤ s/R := (le_div_iff₀ hR).2 (by nlinarith)
  linarith

theorem capSlope_antitone {R : ℝ} (hR : 0 < R) : Antitone (capSlope R) := by
  intro s t hst
  change Real.smoothTransition (2-t/R) ≤ Real.smoothTransition (2-s/R)
  apply Real.smoothTransition.monotone
  have hdiv : s/R ≤ t/R := div_le_div_of_nonneg_right hst hR.le
  linarith

theorem capSlope_deriv_nonpos {R s : ℝ} (hR : 0 < R) :
    deriv (capSlope R) s ≤ 0 := by
  exact (capSlope_antitone hR).deriv_nonpos

theorem radialCap_nonneg {R s : ℝ} (hs : 0 ≤ s) : 0 ≤ radialCap R s := by
  unfold radialCap
  apply intervalIntegral.integral_nonneg_of_forall hs
  intro u
  exact (capSlope_bounds R u).1

theorem radialCap_le {R s : ℝ} (hs : 0 ≤ s) : radialCap R s ≤ s := by
  unfold radialCap
  calc
    (∫ u in (0:ℝ)..s, capSlope R u) ≤ ∫ u in (0:ℝ)..s, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on hs
        ((capSlope_cont R).intervalIntegrable 0 s)
        (continuous_const.intervalIntegrable 0 s)
      intro u hu
      exact (capSlope_bounds R u).2
    _ = s := by simp

theorem radialCap_eq_self {R s : ℝ} (hR : 0 < R) (hs0 : 0 ≤ s) (hs : s ≤ R) :
    radialCap R s = s := by
  unfold radialCap
  calc
    (∫ u in (0:ℝ)..s, capSlope R u) = ∫ u in (0:ℝ)..s, (1:ℝ) := by
      apply intervalIntegral.integral_congr_uIoo
      intro u hu
      have hu' : u ∈ Ioo (0:ℝ) s := by simpa [uIoo_of_le hs0] using hu
      exact capSlope_eq_one hR (le_trans hu'.2.le hs)
    _ = s := by simp

theorem radialCap_constant {R s : ℝ} (hR : 0 < R) (hs : 2*R ≤ s) :
    radialCap R s = radialCap R (2*R) := by
  have hcont := capSlope_cont R
  have hi1 : IntervalIntegrable (capSlope R) volume 0 (2*R) := hcont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (capSlope R) volume (2*R) s := hcont.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hz : (∫ u in (2*R)..s, capSlope R u) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact ae_of_all volume fun u hu => by
      apply capSlope_eq_zero hR
      have hu' : u ∈ Ioc (2*R) s := by simpa [uIoc_of_le hs] using hu
      exact le_of_lt hu'.1
  unfold radialCap
  rw [← hadd, hz, add_zero]

def cappedExp (η R s : ℝ) : ℝ := Real.exp (η*radialCap R s)

theorem cappedExp_smooth (η R : ℝ) : ContDiff ℝ ∞ (cappedExp η R) := by
  exact Real.contDiff_exp.comp (contDiff_const.mul (radialCap_smooth R))

theorem cappedExp_hasDerivAt (η R s : ℝ) :
    HasDerivAt (cappedExp η R) (η*capSlope R s*cappedExp η R s) s := by
  have hinner : HasDerivAt (fun u => η*radialCap R u) (η*capSlope R s) s := by
    simpa [mul_comm] using (radialCap_hasDerivAt R s).const_mul η
  have h := (Real.hasDerivAt_exp (η*radialCap R s)).comp s hinner
  convert h using 1
  · rfl
  · simp only [cappedExp]
    ring

theorem cappedExp_deriv (η R s : ℝ) :
    deriv (cappedExp η R) s = η*capSlope R s*cappedExp η R s :=
  (cappedExp_hasDerivAt η R s).deriv

theorem cappedExp_second_deriv (η R s : ℝ) :
    deriv (deriv (cappedExp η R)) s =
      cappedExp η R s * (η*deriv (capSlope R) s + η^2*(capSlope R s)^2) := by
  have hcap : HasDerivAt (capSlope R) (deriv (capSlope R) s) s :=
    ((capSlope_smooth R).differentiable (by simp) s).hasDerivAt
  have hslope : HasDerivAt (fun u => η*capSlope R u)
      (η*deriv (capSlope R) s) s := by
    simpa [mul_comm] using hcap.const_mul η
  have hExp := cappedExp_hasDerivAt η R s
  have hprod := hslope.mul hExp
  have hderiv : deriv (cappedExp η R) =
      fun u => η*capSlope R u*cappedExp η R u := by
    funext u
    exact cappedExp_deriv η R u
  rw [hderiv]
  convert hprod.deriv using 1; ring

theorem cappedExp_eq_exp_on_inner {η R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (hsmall : s ≤ R) :
    cappedExp η R s = Real.exp (η*s) := by
  rw [cappedExp,radialCap_eq_self hR hs hsmall]

theorem cappedExp_constant_on_outer {η R s : ℝ} (hR : 0 < R) (hs : 2*R ≤ s) :
    cappedExp η R s = cappedExp η R (2*R) := by
  change Real.exp (η*radialCap R s) = Real.exp (η*radialCap R (2*R))
  rw [radialCap_constant hR hs]

end MomentLaw28

end
end Landau.Sharp
