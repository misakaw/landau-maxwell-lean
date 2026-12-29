module
public import Sharp.TriBayes28GaussianChartSpeed
public import Sharp.TriBayes28Differential
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes

/-- The density of a finite Gaussian mixture after the centered diagonal chart. -/
def gaussianChartMixture3 {n : ℕ} (w : Fin n → ℝ)
    (Q : ℝ → Fin n → TriGauss.Mat) (Y : ℝ → Fin n → Point3)
    (M : Point3) (u₀ : ℝ) : ℝ → Point3 → ℝ :=
  fun u X => ∑ i, w i * chartDensity3 (gaussianFamily3 Q Y) M u₀ u i X

/-- Differentiate a finite Gaussian mixture density through the diagonal chart.
The derivative is the sum of the component densities times their corrected
chart speeds. -/
theorem gaussianChartMixture3_hasDerivAt {n : ℕ}
    (w : Fin n → ℝ) (Q Qdot : ℝ → Fin n → TriGauss.Mat)
    (Y Ydot : ℝ → Fin n → Point3) (M : Point3) (u₀ : ℝ) (X : Point3)
    (hQ : ∀ i, HasDerivAt (fun u => Q u i) (Qdot u₀ i) u₀)
    (hY : ∀ i, HasDerivAt (fun u => Y u i) (Ydot u₀ i) u₀)
    (hpos : ∀ i, (Q u₀ i).PosDef) :
    HasDerivAt (fun u => gaussianChartMixture3 w Q Y M u₀ u X)
      (∑ i, w i * chartDensity3 (gaussianFamily3 Q Y) M u₀ u₀ i X *
        correctedSpeed3
          (fun i X => gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X)
          (fun i X => gaussianScoreFamily3 Q Y u₀ i X) M i X) u₀ := by
  have hcomp (i : Fin n) : HasDerivAt
      (fun u => w i * chartDensity3 (gaussianFamily3 Q Y) M u₀ u i X)
      (w i * (chartDensity3 (gaussianFamily3 Q Y) M u₀ u₀ i X *
        correctedSpeed3
          (fun i X => gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X)
          (fun i X => gaussianScoreFamily3 Q Y u₀ i X) M i X)) u₀ := by
    exact (gaussianChartDensity3_hasDerivAt Q Qdot Y Ydot M u₀ i X
      (hQ i) (hY i) (hpos i)).const_mul (w i)
  have hsum : HasDerivAt
      (fun u => ∑ i, w i * chartDensity3 (gaussianFamily3 Q Y) M u₀ u i X)
      (∑ i, w i * (chartDensity3 (gaussianFamily3 Q Y) M u₀ u₀ i X *
        correctedSpeed3
          (fun i X => gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X)
          (fun i X => gaussianScoreFamily3 Q Y u₀ i X) M i X)) u₀ := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact hcomp i
  have hderiv :
      (∑ i, w i * (chartDensity3 (gaussianFamily3 Q Y) M u₀ u₀ i X *
        correctedSpeed3
          (fun i X => gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X)
          (fun i X => gaussianScoreFamily3 Q Y u₀ i X) M i X)) =
      (∑ i, w i * chartDensity3 (gaussianFamily3 Q Y) M u₀ u₀ i X *
        correctedSpeed3
          (fun i X => gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X)
          (fun i X => gaussianScoreFamily3 Q Y u₀ i X) M i X) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hfinal := hsum.congr_deriv hderiv
  simpa [gaussianChartMixture3] using hfinal.congr_of_eventuallyEq
    (Eventually.of_forall fun u => rfl)

end TriBayes
end
end Landau.Sharp
