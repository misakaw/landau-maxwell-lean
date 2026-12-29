module
public import Sharp.TriBayes28GaussianMixturePath
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes

/-- The parameter score of the positive finite Gaussian mixture in a diagonal
chart is the posterior mean of the component corrected speeds. -/
theorem gaussianChartMixture_log_hasDerivAt3 {n : ℕ}
    (w : Fin n → ℝ) (Q Qdot : ℝ → Fin n → TriGauss.Mat)
    (Y Ydot : ℝ → Fin n → Point3) (M : Point3) (u₀ : ℝ) (X : Point3)
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hQ : ∀ i, HasDerivAt (fun u => Q u i) (Qdot u₀ i) u₀)
    (hY : ∀ i, HasDerivAt (fun u => Y u i) (Ydot u₀ i) u₀)
    (hpos : ∀ i, (Q u₀ i).PosDef) :
    HasDerivAt (fun u => Real.log (gaussianChartMixture3 w Q Y M u₀ u X))
      (AngleMix.posterior w
        (fun i Z => chartDensity3 (gaussianFamily3 Q Y) M u₀ u₀ i Z)
        (fun i Z => correctedSpeed3
          (fun i Z => gaussianVelocityScore3 Q Qdot Y Ydot u₀ i Z)
          (fun i Z => gaussianScoreFamily3 Q Y u₀ i Z) M i Z) X) u₀ := by
  have hden : 0 < gaussianChartMixture3 w Q Y M u₀ u₀ X := by
    have hraw := TriGauss.gaussian_mixture_density_pos
      (fun i => Q u₀ i) (fun i => Y u₀ i) w hpos hw hwSum X
    simpa [gaussianChartMixture3, chartDensity3_base, gaussianFamily3,
      AngleMix.density] using hraw
  have hmix := gaussianChartMixture3_hasDerivAt w Q Qdot Y Ydot M u₀ X
    hQ hY hpos
  have hlog := hmix.log hden.ne'
  have hvalue :
      (∑ i, w i * chartDensity3 (gaussianFamily3 Q Y) M u₀ u₀ i X *
        correctedSpeed3
          (fun i Z => gaussianVelocityScore3 Q Qdot Y Ydot u₀ i Z)
          (fun i Z => gaussianScoreFamily3 Q Y u₀ i Z) M i X) /
        gaussianChartMixture3 w Q Y M u₀ u₀ X =
      AngleMix.posterior w
        (fun i Z => chartDensity3 (gaussianFamily3 Q Y) M u₀ u₀ i Z)
        (fun i Z => correctedSpeed3
          (fun i Z => gaussianVelocityScore3 Q Qdot Y Ydot u₀ i Z)
          (fun i Z => gaussianScoreFamily3 Q Y u₀ i Z) M i Z) X := by
    rfl
  exact hlog.congr_deriv hvalue

end TriBayes
end
end Landau.Sharp
