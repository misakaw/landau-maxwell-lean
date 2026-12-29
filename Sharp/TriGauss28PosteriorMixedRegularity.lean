module
public import Sharp.TriGauss28PosteriorMixedExpand
public import Sharp.TriBayes28GaussianRegular
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.style.haveILetI false

namespace TriGauss
open TriBayes TriEntropy

private theorem component_envelope_growth_integrable {n : ℕ}
    {w : Fin n → ℝ} {C : Fin n → Mat} (h : TriEntropy.Proper w C)
    (Y : Fin n → Point3) (i : Fin n) {f : Point3 → ℝ} {k : ℕ}
    (hf : TriBayes.HasPolynomialGrowth3 f k) (hfc : Continuous f) :
    Integrable (fun X : Point3 => kernel C Y i X*f X) volume := by
  have henv := TriBayes.gaussian_normal_hasEnvelope3 (h.spd i) (Y i)
  have hRcont : Continuous (kernel C Y i) :=
    (normal_smooth (C i) (Y i)).continuous
  exact TriBayes.integrable_product_of_envelope_growth3 henv hf
    ((hRcont.mul hfc).aestronglyMeasurable)

private theorem Proper.feedbackNoise_growth {n : ℕ} {w : Fin n → ℝ}
    {C : Fin n → Mat} (h : TriEntropy.Proper w C)
    (Y H V : Fin n → Point3) (P : Fin n → Mat) (hp : ∀ i, (P i).IsSymm)
    (i : Fin n) :
    TriBayes.HasPolynomialGrowth3
      (feedbackNoise3 w (kernel C Y) H (field C Y) i) 1 := by
  let reg := h.tang_regular Y V hp
  have hpos : ∀ X, TiltMixed.Positive w (kernel C Y) X := by
    intro X
    exact ⟨fun k => mul_nonneg (h.wt k) (normal_pos (h.spd k) (Y k) X).le,
      h.pos Y X⟩
  have hpost (j : Fin 3) : TriBayes.HasPolynomialGrowth3
      (AngleMix.posterior w (kernel C Y) (fun k X => (field C Y k X) j)) 1 :=
    posterior_hasPolynomialGrowth3 w (kernel C Y)
      (fun k X => (field C Y k X) j) 1 hpos (fun k => reg.scoreBound k j)
  have hpostHS (j : Fin 3) : TriBayes.HasPolynomialGrowth3
      (AngleMix.posterior w (kernel C Y)
        (fun k X => H k j*(field C Y k X) j)) 1 := by
    apply posterior_hasPolynomialGrowth3 w (kernel C Y)
    · exact hpos
    · intro k
      exact (TriBayes.HasPolynomialGrowth3.constant (H k j) 0).mul
        (reg.scoreBound k j)
  have hcoord (j : Fin 3) : TriBayes.HasPolynomialGrowth3
      (fun X => TiltMixed.noise w (kernel C Y)
        (fun k _ => H k j) (fun k Z => (field C Y k Z) j) i X) 1 := by
    unfold TiltMixed.noise TiltMixed.obs
    exact (TriBayes.HasPolynomialGrowth3.constant (H i j) 0).mul
        (hpost j).neg |>.add (hpostHS j)
  unfold feedbackNoise3
  exact TriBayes.HasPolynomialGrowth3.sum
    (fun j X => TiltMixed.noise w (kernel C Y)
      (fun k _ => H k j) (fun k Z => (field C Y k Z) j) i X) 1 hcoord

private theorem Proper.biasScore_growth {n : ℕ} {w : Fin n → ℝ}
    {C : Fin n → Mat} (h : TriEntropy.Proper w C)
    (Y H : Fin n → Point3) (i : Fin n) :
    TriBayes.HasPolynomialGrowth3
      (fun X => TriBayes.dot3 (H i)
        (TriBayes.observedNegativeScore3 w (kernel C Y) (field C Y) X)) 1 := by
  let reg := h.tang_regular Y (fun _ => 0)
    (fun k => TriEntropy.zero_symmetric k)
  have hpos : ∀ X, TiltMixed.Positive w (kernel C Y) X := by
    intro X
    exact ⟨fun k => mul_nonneg (h.wt k) (normal_pos (h.spd k) (Y k) X).le,
      h.pos Y X⟩
  have hcoord (j : Fin 3) : TriBayes.HasPolynomialGrowth3
      (fun X => TriBayes.observedNegativeScore3 w (kernel C Y) (field C Y) X j) 1 := by
    simpa [TriBayes.observedNegativeScore3] using
      (posterior_hasPolynomialGrowth3 w (kernel C Y)
        (fun k X => (field C Y k X) j) 1 hpos
          (fun k => reg.scoreBound k j)).neg
  exact TriBayes.HasPolynomialGrowth3.dot (u := H i) hcoord

theorem Proper.feedback_factors_integrable {n : ℕ} {w : Fin n → ℝ}
    {C P : Fin n → Mat} (h : TriEntropy.Proper w C)
    (Y H V : Fin n → Point3) (hp : ∀ i, (P i).IsSymm) :
    (∀ i, Integrable (fun X : Point3 => kernel C Y i X*
      (TriEntropy.tang C Y V P i X)^2) volume) ∧
    (∀ i, Integrable (fun X : Point3 => kernel C Y i X*
      (feedbackNoise3 w (kernel C Y) H (field C Y) i X)^2) volume) ∧
    (∀ i, Integrable (fun X : Point3 => kernel C Y i X*
      TriEntropy.tang C Y V P i X*
        feedbackNoise3 w (kernel C Y) H (field C Y) i X) volume) := by
  let reg := h.tang_regular Y V hp
  have hTcont : ∀ i, Continuous (TriEntropy.tang C Y V P i) :=
    fun i => (reg.speedSmooth i).continuous
  have hGcont : ∀ i, Continuous
      (feedbackNoise3 w (kernel C Y) H (field C Y) i) := by
    intro i
    have hscore (j : Fin 3) : Continuous
        (fun X => (field C Y i X) j) := (reg.scoreSmooth i j).continuous
    have hpost (j : Fin 3) : Continuous
        (AngleMix.posterior w (kernel C Y)
          (fun k X => (field C Y k X) j)) :=
      posterior_continuous (fun k => (normal_smooth (C k) (Y k)).continuous)
        (fun k => (reg.scoreSmooth k j).continuous) (h.pos Y)
    unfold feedbackNoise3
    exact continuous_finsetSum Finset.univ fun j hj => by
      unfold TiltMixed.noise TiltMixed.obs
      have hmix : Continuous (AngleMix.posterior w (kernel C Y)
          (fun k X => H k j*(field C Y k X) j)) :=
        posterior_continuous (fun k => (normal_smooth (C k) (Y k)).continuous)
          (fun k => (continuous_const.mul (reg.scoreSmooth k j).continuous)) (h.pos Y)
      exact (continuous_const.mul (hpost j).neg).add hmix
  constructor
  · intro i
    exact component_envelope_growth_integrable h Y i
      (by
        have ht := (reg.speedBound i).mul (reg.speedBound i)
        simpa [pow_two] using ht)
      ((hTcont i).pow 2)
  constructor
  · intro i
    exact component_envelope_growth_integrable h Y i
      (by
        have hg := Proper.feedbackNoise_growth h Y H V P hp i
        have hgg := hg.mul hg
        simpa [pow_two] using hgg) ((hGcont i).pow 2)
  · intro i
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      component_envelope_growth_integrable h Y i
        ((Proper.feedbackNoise_growth h Y H V P hp i).mul (reg.speedBound i))
        ((hGcont i).mul (hTcont i))

theorem Proper.bias_factors_integrable {n : ℕ} {w : Fin n → ℝ}
    {C : Fin n → Mat} (h : TriEntropy.Proper w C)
    (Y H V : Fin n → Point3) :
    (∀ i, Integrable (fun X : Point3 => kernel C Y i X*
      (TriEntropy.tang C Y V 0 i X)^2) volume) ∧
    (∀ i, Integrable (fun X : Point3 => kernel C Y i X*
      (TriBayes.dot3 (H i)
        (TriBayes.observedNegativeScore3 w (kernel C Y) (field C Y) X))^2) volume) ∧
    (∀ i, Integrable (fun X : Point3 => kernel C Y i X*
      TriEntropy.tang C Y V 0 i X*
        TriBayes.dot3 (H i)
          (TriBayes.observedNegativeScore3 w (kernel C Y) (field C Y) X)) volume) := by
  let reg := h.tang_regular Y V (fun i => TriEntropy.zero_symmetric i)
  have hTcont : ∀ i, Continuous (TriEntropy.tang C Y V 0 i) :=
    fun i => (reg.speedSmooth i).continuous
  have hscoreSmooth : ∀ k j, Continuous (fun X : Point3 => (field C Y k X) j) := by
    intro k j
    exact (reg.scoreSmooth k j).continuous
  have hpostCont : ∀ j, Continuous (AngleMix.posterior w (kernel C Y)
      (fun k X => (field C Y k X) j)) := by
    intro j
    exact posterior_continuous
      (fun k => (normal_smooth (C k) (Y k)).continuous)
      (fun k => hscoreSmooth k j) (h.pos Y)
  have hGcont : ∀ i, Continuous (fun X : Point3 =>
      TriBayes.dot3 (H i)
        (TriBayes.observedNegativeScore3 w (kernel C Y) (field C Y) X)) := by
    intro i
    unfold TriBayes.dot3
    exact continuous_finsetSum Finset.univ fun j hj =>
      continuous_const.mul (hpostCont j).neg
  constructor
  · intro i
    exact component_envelope_growth_integrable h Y i
      (by
        have ht := (reg.speedBound i).mul (reg.speedBound i)
        simpa [pow_two] using ht)
      ((hTcont i).pow 2)
  constructor
  · intro i
    exact component_envelope_growth_integrable h Y i
      (by
        have hg := Proper.biasScore_growth h Y H i
        have hgg := hg.mul hg
        simpa [pow_two] using hgg) ((hGcont i).pow 2)
  · intro i
    simpa [mul_assoc, mul_left_comm, mul_comm] using component_envelope_growth_integrable h Y i
        ((Proper.biasScore_growth h Y H i).mul (reg.speedBound i))
        ((hGcont i).mul (hTcont i))

end TriGauss
end
end Landau.Sharp
