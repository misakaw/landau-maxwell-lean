module
public import Sharp.Veil29MixturePathEndpoint
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- Fixed-observation score discrepancy bound by the path integral of the
labelled Gaussian envelope. -/
theorem scaleMixture_root_score_endpoint_envelope
    {n : ℕ} (weight σ τ : Fin n → ℝ) (x : Space 1) (c : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hc : 0 < c) (hσ : ∀ i, Real.sqrt c ≤ σ i)
    (hτ : ∀ i, Real.sqrt c ≤ τ i) :
    (scaleMixtureRootScorePath weight σ τ x 0)^2 ≤
      ∫ q in (0:ℝ)..1, ∑ i, weight i *
        gauss (d := 1) (scalePath σ τ q i ^ 2) x *
          ((τ i - σ i)^2 / c^2 *
            ((x 0 / scalePath σ τ q i)^2 *
              envelope ((x 0 / scalePath σ τ q i)^2))) := by
  have hhsσ : ∀ i, 0 < σ i := fun i =>
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hσ i)
  have hhsτ : ∀ i, 0 < τ i := fun i =>
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i)
  have hbase := scaleMixture_root_score_endpoint_sq_le weight σ τ x
    hw hsum hhsσ hhsτ
  have hcont := scaleMixtureRootScoreSlope_continuousOn weight σ τ x
    hw hsum hhsσ hhsτ
  have hEcont : ContinuousOn (fun q => ∑ i, weight i *
      gauss (d := 1) (scalePath σ τ q i ^ 2) x *
        ((τ i - σ i)^2 / c^2 *
          ((x 0 / scalePath σ τ q i)^2 *
            envelope ((x 0 / scalePath σ τ q i)^2)))) (Icc (0:ℝ) 1) := by
    have hscaleCont : ∀ i, ContinuousOn (fun q => scalePath σ τ q i) (Icc (0:ℝ) 1) := by
      intro i
      unfold scalePath
      fun_prop
    have hgauss : ∀ i, ContinuousOn
        (fun q => gauss (d := 1) (scalePath σ τ q i ^ 2) x) (Icc (0:ℝ) 1) := by
      intro i
      have hp : ∀ q ∈ Icc (0:ℝ) 1, 0 < scalePath σ τ q i := by
        intro q hq
        exact scalePath_pos σ τ q i hq.1 hq.2 (hhsσ i) (hhsτ i)
      have hvar : ContinuousOn (fun q => scalePath σ τ q i ^ 2) (Icc (0:ℝ) 1) :=
        (hscaleCont i).pow 2
      have harg : ContinuousOn (fun q => Real.pi * (2 * scalePath σ τ q i ^ 2))
          (Icc (0:ℝ) 1) := by fun_prop
      have hsqrt : ContinuousOn
          (fun q => Real.sqrt (Real.pi * (2 * scalePath σ τ q i ^ 2)))
          (Icc (0:ℝ) 1) := Real.continuous_sqrt.continuousOn.comp harg
            (fun _ _ => Set.mem_univ _)
      have hsqrt_ne : ∀ q ∈ Icc (0:ℝ) 1,
          Real.sqrt (Real.pi * (2 * scalePath σ τ q i ^ 2)) ≠ 0 := by
        intro q hq
        have hpi := hp q hq
        positivity
      have hden : ∀ q ∈ Icc (0:ℝ) 1, 2 * scalePath σ τ q i ^ 2 ≠ 0 := by
        intro q hq
        have hpi := hp q hq
        positivity
      have hexpArg : ContinuousOn (fun q => -(r2 x) / (2 * scalePath σ τ q i ^ 2))
          (Icc (0:ℝ) 1) := continuousOn_const.div (continuousOn_const.mul hvar) hden
      have hexp : ContinuousOn (fun q => Real.exp (-(r2 x) / (2 * scalePath σ τ q i ^ 2)))
          (Icc (0:ℝ) 1) := Real.continuous_exp.continuousOn.comp hexpArg
            (fun _ _ => Set.mem_univ _)
      unfold Landau.Velocity.gauss
      exact (hsqrt.inv₀ hsqrt_ne).pow 1 |>.mul hexp
    have hp : ∀ i, ContinuousOn (fun q =>
        weight i * gauss (d := 1) (scalePath σ τ q i ^ 2) x *
          ((τ i - σ i)^2 / c^2 *
            ((x 0 / scalePath σ τ q i)^2 *
              envelope ((x 0 / scalePath σ τ q i)^2)))) (Icc (0:ℝ) 1) := by
      intro i
      have hpath := hscaleCont i
      have hpathne : ∀ q ∈ Icc (0:ℝ) 1, scalePath σ τ q i ≠ 0 := by
        intro q hq
        exact (scalePath_pos σ τ q i hq.1 hq.2 (hhsσ i) (hhsτ i)).ne'
      have hz : ContinuousOn (fun q => (x 0 / scalePath σ τ q i)^2)
          (Icc (0:ℝ) 1) := by
        exact (continuousOn_const.div hpath hpathne).pow 2
      have henv : ContinuousOn (fun q => envelope ((x 0 / scalePath σ τ q i)^2))
          (Icc (0:ℝ) 1) := by
        unfold envelope
        fun_prop
      have hcoef : ContinuousOn (fun _ : ℝ => (τ i - σ i)^2 / c^2)
          (Icc (0:ℝ) 1) := continuousOn_const
      exact (continuousOn_const.mul (hgauss i)).mul
        (hcoef.mul (hz.mul henv))
    exact continuousOn_finsetSum Finset.univ fun i hi => hp i
  have hIntL : IntervalIntegrable
      (fun q => (scaleMixtureRootScoreSlope weight σ τ x q)^2) volume 0 1 :=
    (hcont.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hIntR : IntervalIntegrable
      (fun q => ∑ i, weight i * gauss (d := 1) (scalePath σ τ q i ^ 2) x *
        ((τ i - σ i)^2 / c^2 *
          ((x 0 / scalePath σ τ q i)^2 *
            envelope ((x 0 / scalePath σ τ q i)^2)))) volume 0 1 :=
    hEcont.intervalIntegrable_of_Icc (by norm_num)
  have hle : ∀ q ∈ Icc (0:ℝ) 1,
      (scaleMixtureRootScoreSlope weight σ τ x q)^2 ≤
        ∑ i, weight i * gauss (d := 1) (scalePath σ τ q i ^ 2) x *
          ((τ i - σ i)^2 / c^2 *
            ((x 0 / scalePath σ τ q i)^2 *
              envelope ((x 0 / scalePath σ τ q i)^2))) := by
    intro q hq
    have hderiv := scaleMixtureRootScorePath_hasDerivAt weight σ τ x q
      hw hsum hq.1 hq.2 hhsσ hhsτ
    have hpoint := scaleMixture_root_score_deriv_sq_le weight σ τ q x c
      hw hsum hq.1 hq.2 hc hσ hτ
    have hpoint' := hpoint
    change (deriv (scaleMixtureRootScorePath weight σ τ x) q)^2 ≤ _ at hpoint'
    rw [hderiv.deriv] at hpoint'
    exact hpoint'
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    hIntL hIntR hle
  exact hbase.trans hmono

end Veil29
end
end Landau.Sharp
