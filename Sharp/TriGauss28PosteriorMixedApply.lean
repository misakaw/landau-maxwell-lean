module
public import Sharp.TriEntropy28Inputs
public import Sharp.TriGauss28PosteriorMixedRegularity
public import Sharp.TriGauss28PosteriorMixedFeedback
public import Sharp.TriGauss28PosteriorMixedPair
public import Sharp.TriGauss28PosteriorMixedW
public import Sharp.TriGauss28PosteriorMixedCauchyCold
public import Sharp.TriGauss28Posterior
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace TriGauss
open TriBayes TriEntropy AngleMix

theorem Proper.feedback_value_eq {n : ℕ} {w : Fin n → ℝ}
    {C P : Fin n → Mat} (h : TriEntropy.Proper w C)
    (Y H V : Fin n → Point3) (hp : ∀ i, (P i).IsSymm) :
    TriEntropy.feedback w C Y H V P =
      ∑ i, w i*(∫ X : Point3, kernel C Y i X*
        TriEntropy.tang C Y V P i X*feedbackNoise3 w (kernel C Y)
          H (field C Y) i X) := by
  let F : Fin n → Point3 → ℝ := TriEntropy.tang C Y V P
  let G : Fin n → Point3 → ℝ := feedbackNoise3 w (kernel C Y) H (field C Y)
  have hfactors := TriGauss.Proper.feedback_factors_integrable h Y H V hp
  have hmean := h.back_mean Y H V hp
  have hback : TriEntropy.back w C Y H V P =
      AngleMix.numerator w (kernel C Y) (fun i X => F i X*G i X) := by
    funext X
    simp [TriEntropy.back, F, G, TriBayes.secondTerm3,
      TriBayes.thirdTerm3, AngleMix.numerator,
      AngleMix.jointPosteriorProduct, feedbackNoise3_eq]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hnum := integral_numerator_sum w (kernel C Y)
    (fun i X => F i X*G i X) (by
      intro i
      simpa [F, G, mul_assoc] using hfactors.2.2 i)
  calc
    TriEntropy.feedback w C Y H V P = ∫ X, TriEntropy.back w C Y H V P X := hmean.value.symm
    _ = ∫ X, AngleMix.numerator w (kernel C Y) (fun i X => F i X*G i X) X := by rw [hback]
    _ = ∑ i, w i*(∫ X, kernel C Y i X*(F i X*G i X)) := hnum.2
    _ = ∑ i, w i*(∫ X, kernel C Y i X*TriEntropy.tang C Y V P i X*
        feedbackNoise3 w (kernel C Y) H (field C Y) i X) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply integral_congr_ae
      filter_upwards [] with X
      ring

theorem Proper.bias_value_eq {n : ℕ} {w : Fin n → ℝ}
    {C : Fin n → Mat} (h : TriEntropy.Proper w C)
    (Y H V : Fin n → Point3) :
    TriEntropy.bias w C Y H V =
      ∑ i, w i*(∫ X : Point3, kernel C Y i X*
        TriEntropy.tang C Y V 0 i X*
        dot3 (H i) (observedNegativeScore3 w (kernel C Y) (field C Y) X)) := by
  let F : Fin n → Point3 → ℝ := TriEntropy.tang C Y V 0
  let G : Fin n → Point3 → ℝ := fun i X =>
    dot3 (H i) (observedNegativeScore3 w (kernel C Y) (field C Y) X)
  have hfactors := TriGauss.Proper.bias_factors_integrable h Y H V
  have hnum := integral_numerator_sum w (kernel C Y)
    (fun i X => F i X*G i X) (by
      intro i
      simpa [F, G, mul_assoc] using hfactors.2.2 i)
  calc
    TriEntropy.bias w C Y H V =
        ∫ X, AngleMix.numerator w (kernel C Y) (fun i X => F i X*G i X) X := by
          congr 1
    _ = ∑ i, w i*(∫ X, kernel C Y i X*(F i X*G i X)) := hnum.2
    _ = ∑ i, w i*(∫ X, kernel C Y i X*TriEntropy.tang C Y V 0 i X*
        dot3 (H i) (observedNegativeScore3 w (kernel C Y) (field C Y) X)) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply integral_congr_ae
      filter_upwards [] with X
      ring

theorem Proper.feedback_bound {n : ℕ} {w : Fin n → ℝ}
    {C P : Fin n → Mat} (h : TriEntropy.Proper w C)
    (Y H V : Fin n → Point3) (hp : ∀ i, (P i).IsSymm)
    {costBound noiseBound : ℝ}
    (hcost : ∑ i, w i*(∫ X : Point3, kernel C Y i X*
      (TriEntropy.tang C Y V P i X)^2) ≤ costBound)
    (hnoise : (∫ X : Point3, AngleMix.numerator w (kernel C Y)
      (fun i X => (feedbackNoise3 w (kernel C Y) H (field C Y) i X)^2) X) ≤ noiseBound) :
    (TriEntropy.feedback w C Y H V P)^2 ≤ costBound*noiseBound := by
  let F : Fin n → Point3 → ℝ := TriEntropy.tang C Y V P
  let G : Fin n → Point3 → ℝ := feedbackNoise3 w (kernel C Y) H (field C Y)
  let D : Fin n → Point3 → ℝ := kernel C Y
  let reg := h.tang_regular Y V hp
  have hfactors := TriGauss.Proper.feedback_factors_integrable h Y H V hp
  have hDnonneg : ∀ i X, 0 ≤ D i X := fun i X => (normal_pos (h.spd i) (Y i) X).le
  have hDcont : ∀ i, Continuous (D i) := fun i => (normal_smooth (C i) (Y i)).continuous
  have hFcont : ∀ i, Continuous (F i) := fun i => (reg.speedSmooth i).continuous
  have hGcont : ∀ i, Continuous (G i) := by
    intro i
    have hpost (j : Fin 3) : Continuous
        (AngleMix.posterior w D (fun k X => (field C Y k X) j)) :=
      posterior_continuous hDcont (fun k => (reg.scoreSmooth k j).continuous) (h.pos Y)
    unfold G feedbackNoise3
    exact continuous_finsetSum Finset.univ fun j hj => by
      unfold TiltMixed.noise TiltMixed.obs
      have hmix : Continuous (AngleMix.posterior w D
          (fun k X => H k j*(field C Y k X) j)) :=
        posterior_continuous hDcont
          (fun k => continuous_const.mul (reg.scoreSmooth k j).continuous) (h.pos Y)
      exact (continuous_const.mul (hpost j).neg).add hmix
  exact feedback_integral_cauchy w D F G (TriEntropy.feedback w C Y H V P)
    costBound noiseBound h.wt hDnonneg hDcont hFcont hGcont
    hfactors.1 hfactors.2.1 (TriGauss.Proper.feedback_value_eq h Y H V hp) hcost hnoise

theorem Proper.bias_bound {n : ℕ} {w : Fin n → ℝ}
    {C : Fin n → Mat} (h : TriEntropy.Proper w C)
    (Y H V : Fin n → Point3) {costBound scoreBound : ℝ}
    (hcost : ∑ i, w i*(∫ X : Point3, kernel C Y i X*
      (TriEntropy.tang C Y V 0 i X)^2) ≤ costBound)
    (hscore : (∫ X : Point3, AngleMix.numerator w (kernel C Y)
      (fun i X => (dot3 (H i)
        (observedNegativeScore3 w (kernel C Y) (field C Y) X))^2) X) ≤ scoreBound) :
    (TriEntropy.bias w C Y H V)^2 ≤ costBound*scoreBound := by
  let F : Fin n → Point3 → ℝ := TriEntropy.tang C Y V 0
  let G : Fin n → Point3 → ℝ := fun i X =>
    dot3 (H i) (observedNegativeScore3 w (kernel C Y) (field C Y) X)
  let D : Fin n → Point3 → ℝ := kernel C Y
  let reg := h.tang_regular Y V (fun i => TriEntropy.zero_symmetric i)
  have hfactors := TriGauss.Proper.bias_factors_integrable h Y H V
  have hnum := integral_numerator_sum w (kernel C Y)
    (fun i X => (dot3 (H i) (observedNegativeScore3 w (kernel C Y) (field C Y) X))^2)
    hfactors.2.1
  have hscore' : ∑ i, w i*(∫ X : Point3, kernel C Y i X*
      (dot3 (H i) (observedNegativeScore3 w (kernel C Y) (field C Y) X))^2) ≤ scoreBound := by
    rw [← hnum.2]
    exact hscore
  have hDnonneg : ∀ i X, 0 ≤ D i X := fun i X => (normal_pos (h.spd i) (Y i) X).le
  have hDcont : ∀ i, Continuous (D i) := fun i => (normal_smooth (C i) (Y i)).continuous
  have hFcont : ∀ i, Continuous (F i) := fun i => (reg.speedSmooth i).continuous
  have hGcont : ∀ i, Continuous (G i) := by
    intro i
    have hpost (j : Fin 3) : Continuous
        (AngleMix.posterior w D (fun k X => (field C Y k X) j)) :=
      posterior_continuous hDcont (fun k => (reg.scoreSmooth k j).continuous) (h.pos Y)
    unfold G TriBayes.dot3
    exact continuous_finsetSum Finset.univ fun j hj => continuous_const.mul (hpost j).neg
  exact bias_integral_cauchy w D F G (TriEntropy.bias w C Y H V)
    costBound scoreBound h.wt hDnonneg hDcont hFcont hGcont
    hfactors.1 hfactors.2.1 (TriGauss.Proper.bias_value_eq h Y H V) hcost hscore'

end TriGauss
end
end Landau.Sharp
