module
public import Sharp.TriGauss28FiniteLabelCauchy
public import Sharp.TriEntropy28Values
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

namespace TriGauss

/-- Cauchy backend for the combined score and posterior-score feedback. The
identity hypothesis is supplied by `Proper.back_mean` after its pointwise
posterior-noise expansion. -/
theorem feedback_integral_cauchy {n : ℕ} (w : Fin n → ℝ)
    (D F G : Fin n → Point → ℝ) (feedbackValue costBound noiseBound : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hD : ∀ i X, 0 ≤ D i X)
    (hDcont : ∀ i, Continuous (D i))
    (hFcont : ∀ i, Continuous (F i)) (hGcont : ∀ i, Continuous (G i))
    (hF2 : ∀ i, Integrable (fun X : Point => D i X*(F i X)^2) volume)
    (hG2 : ∀ i, Integrable (fun X : Point => D i X*(G i X)^2) volume)
    (hvalue : feedbackValue =
      ∑ i, w i*(∫ X : Point, D i X*F i X*G i X))
    (hcost : ∑ i, w i*(∫ X : Point, D i X*(F i X)^2) ≤ costBound)
    (hnoise : (∫ X : Point, AngleMix.numerator w D
      (fun i X => (G i X)^2) X) ≤ noiseBound) :
    feedbackValue^2 ≤ costBound*noiseBound := by
  have hcs := finite_label_integral_cauchy w D F G hw hD hDcont hFcont hGcont hF2 hG2
  have hnoise' : ∑ i, w i*(∫ X : Point, D i X*(G i X)^2) ≤ noiseBound := by
    have hnum := integral_numerator_sum w D (fun i X => (G i X)^2) hG2
    rw [hnum.2] at hnoise
    exact hnoise
  have hF0 : 0 ≤ ∑ i, w i*(∫ X : Point, D i X*(F i X)^2) := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hw i) (integral_nonneg fun X => mul_nonneg (hD i X) (sq_nonneg (F i X)))
  have hG0 : 0 ≤ ∑ i, w i*(∫ X : Point, D i X*(G i X)^2) := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hw i) (integral_nonneg fun X => mul_nonneg (hD i X) (sq_nonneg (G i X)))
  have hcost0 : 0 ≤ costBound := hF0.trans hcost
  rw [hvalue]
  calc
    (∑ i, w i*(∫ X : Point, D i X*F i X*G i X))^2 ≤
        (∑ i, w i*(∫ X : Point, D i X*(F i X)^2)) *
          (∑ i, w i*(∫ X : Point, D i X*(G i X)^2)) := hcs
    _ ≤ costBound*noiseBound := by
      calc
        (∑ i, w i*(∫ X : Point, D i X*(F i X)^2)) *
            (∑ i, w i*(∫ X : Point, D i X*(G i X)^2)) ≤
          costBound * (∑ i, w i*(∫ X : Point, D i X*(G i X)^2)) :=
            mul_le_mul_of_nonneg_right hcost hG0
        _ ≤ costBound*noiseBound := mul_le_mul_of_nonneg_left hnoise' hcost0

/-- Cauchy backend for the bias term, kept separate from the posterior-noise
feedback bound so callers can use the sharper hot or cold score moment. -/
theorem bias_integral_cauchy {n : ℕ} (w : Fin n → ℝ)
    (D F G : Fin n → Point → ℝ) (biasValue costBound scoreBound : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hD : ∀ i X, 0 ≤ D i X)
    (hDcont : ∀ i, Continuous (D i))
    (hFcont : ∀ i, Continuous (F i)) (hGcont : ∀ i, Continuous (G i))
    (hF2 : ∀ i, Integrable (fun X : Point => D i X*(F i X)^2) volume)
    (hG2 : ∀ i, Integrable (fun X : Point => D i X*(G i X)^2) volume)
    (hvalue : biasValue =
      ∑ i, w i*(∫ X : Point, D i X*F i X*G i X))
    (hcost : ∑ i, w i*(∫ X : Point, D i X*(F i X)^2) ≤ costBound)
    (hscore : ∑ i, w i*(∫ X : Point, D i X*(G i X)^2) ≤ scoreBound) :
    biasValue^2 ≤ costBound*scoreBound := by
  have hcs := finite_label_integral_cauchy w D F G hw hD hDcont hFcont hGcont hF2 hG2
  have hF0 : 0 ≤ ∑ i, w i*(∫ X : Point, D i X*(F i X)^2) := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hw i) (integral_nonneg fun X => mul_nonneg (hD i X) (sq_nonneg (F i X)))
  have hG0 : 0 ≤ ∑ i, w i*(∫ X : Point, D i X*(G i X)^2) := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hw i) (integral_nonneg fun X => mul_nonneg (hD i X) (sq_nonneg (G i X)))
  have hcost0 : 0 ≤ costBound := hF0.trans hcost
  rw [hvalue]
  calc
    (∑ i, w i*(∫ X : Point, D i X*F i X*G i X))^2 ≤
        (∑ i, w i*(∫ X : Point, D i X*(F i X)^2)) *
          (∑ i, w i*(∫ X : Point, D i X*(G i X)^2)) := hcs
    _ ≤ costBound*scoreBound := by
      calc
        (∑ i, w i*(∫ X : Point, D i X*(F i X)^2)) *
            (∑ i, w i*(∫ X : Point, D i X*(G i X)^2)) ≤
          costBound * (∑ i, w i*(∫ X : Point, D i X*(G i X)^2)) :=
            mul_le_mul_of_nonneg_right hcost hG0
        _ ≤ costBound*scoreBound := mul_le_mul_of_nonneg_left hscore hcost0

end TriGauss
end
end Landau.Sharp
