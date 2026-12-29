module
public import Sharp.TriGauss28PosteriorMixedW
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace TriGauss

private theorem inverse_coordinate_nonneg {P : Mat} (hP : P.PosDef) (j : Fin 3) :
    0 ≤ (P⁻¹) j j := by
  have hQ : (P⁻¹).PosDef := hP.inv
  have hform := (Matrix.posDef_iff_dotProduct_mulVec).mp hQ
  have he : (Pi.single j (1:ℝ) : Point) ≠ 0 := by
    intro hz
    have hj := congrFun hz j
    simp at hj
  have hquad := hform.2 he
  have hentry : (Pi.single j (1:ℝ) : Point) ⬝ᵥ
      ((P⁻¹) *ᵥ Pi.single j (1:ℝ)) = (P⁻¹) j j := by
    rw [single_dotProduct]
    simp [Matrix.mulVec]
  simpa [hentry] using hquad.le

/-- The observed mixture score has no more second moment than the weighted
average of the component score variances. -/
theorem gaussian_observed_score_second_bound {n : ℕ}
    (P : Fin n → Mat) (Y : Fin n → Point) (w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (hw : ∀ i, 0 ≤ w i)
    (hwSum : ∑ i, w i = 1) (j : Fin 3) :
    (∫ X : Point, AngleMix.density w
      (fun i X => normal (P i) (Y i) X) X *
      (AngleMix.posterior w (fun i X => normal (P i) (Y i) X)
        (fun i X => score (P i) (Y i) X j) X)^2) ≤
      ∑ i, w i*((P i)⁻¹) j j := by
  let D : Fin n → Point → ℝ := fun i X => normal (P i) (Y i) X
  let S : Fin n → Point → ℝ := fun i X => score (P i) (Y i) X j
  have hpositive := gaussian_mixture_density_pos P Y w hP hw hwSum
  have hentry : ∀ i X, 0 ≤ w i*D i X := by
    intro i X
    exact mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le
  have hRcont : ∀ i, Continuous (D i) := fun i =>
    (normal_smooth (P i) (Y i)).continuous
  have hScont : ∀ i, Continuous (S i) := by
    intro i
    change Continuous (fun X : Point => ((P i)⁻¹ *ᵥ (X-Y i)) j)
    fun_prop
  have hcomponent : ∀ i, Integrable
      (fun X : Point => D i X*(S i X)^2) volume := by
    intro i
    have hm := score_mean_two (hP i) (Y i) j j
    have heq : (fun X : Point => D i X*(S i X)^2) =
        fun X => score (P i) (Y i) X j * score (P i) (Y i) X j *
          normal (P i) (Y i) X := by
      funext X
      dsimp [D, S]
      ring
    rw [heq]
    exact hm.integrable
  have hnum := integral_numerator_sum w D
    (fun i X => (S i X)^2) hcomponent
  have hnumI : Integrable (fun X : Point =>
      AngleMix.numerator w D (fun i X => (S i X)^2) X) volume := hnum.1
  have hnumValue : (∫ X : Point,
      AngleMix.numerator w D (fun i X => (S i X)^2) X) =
      ∑ i, w i*((P i)⁻¹) j j := by
    rw [hnum.2]
    apply Finset.sum_congr rfl
    intro i hi
    have hm := score_mean_two (hP i) (Y i) j j
    have heq : (∫ X : Point, D i X*(S i X)^2) = ((P i)⁻¹) j j := by
      have hfun : (fun X : Point => D i X*(S i X)^2) =
          fun X => score (P i) (Y i) X j * score (P i) (Y i) X j *
            normal (P i) (Y i) X := by
        funext X
        dsimp [D, S]
        ring
      rw [hfun]
      exact hm.value
    exact congrArg (fun z : ℝ => w i*z) heq
  let F : Point → ℝ := fun X => AngleMix.density w D X *
    (AngleMix.posterior w D S X)^2
  have hDcont : Continuous (AngleMix.density w D) := by
    unfold AngleMix.density
    exact continuous_finsetSum Finset.univ
      (fun i hi => continuous_const.mul (hRcont i))
  have hFcont : Continuous F := by
    dsimp [F]
    exact hDcont.mul ((posterior_continuous hRcont hScont hpositive).pow 2)
  have hFle : ∀ X, 0 ≤ F X ∧
      F X ≤ AngleMix.numerator w D (fun i X => (S i X)^2) X := by
    intro X
    let hp : TiltMixed.Positive w D X := ⟨fun i => hentry i X, hpositive X⟩
    letI : IsProbabilityMeasure (TiltMixed.bayes w D X) := hp.prob
    have hscore : (AngleMix.posterior w D S X)^2 ≤
        AngleMix.posterior w D (fun i Z => (S i Z)^2) X := by
      have hmem : MemLp (fun i : Fin n => S i X) 2 (TiltMixed.bayes w D X) := by
        unfold TiltMixed.bayes
        exact TiltMixed.discrete_lp _ _
      have hj := TiltMixed.jensen (fun i : Fin n => S i X) hmem
      calc
        (AngleMix.posterior w D S X)^2 =
            (∫ i, S i X ∂TiltMixed.bayes w D X)^2 := by rw [← hp.expect]
        _ ≤ ∫ i, (S i X)^2 ∂TiltMixed.bayes w D X := hj
        _ = AngleMix.posterior w D (fun i Z => (S i Z)^2) X :=
          hp.expect (fun i Z => (S i Z)^2)
    have hrec := hp.numerator_eq (fun i Z => (S i Z)^2)
    rw [hp.expect (fun i Z => (S i Z)^2)] at hrec
    constructor
    · dsimp [F]
      exact mul_nonneg (hpositive X).le (sq_nonneg _)
    · dsimp [F]
      calc
        AngleMix.density w D X * (AngleMix.posterior w D S X)^2 ≤
            AngleMix.density w D X *
              AngleMix.posterior w D (fun i Z => (S i Z)^2) X :=
          mul_le_mul_of_nonneg_left hscore (hpositive X).le
        _ = AngleMix.numerator w D (fun i Z => (S i Z)^2) X := hrec.symm
  have hFI : Integrable F volume := by
    apply hnumI.mono' hFcont.aestronglyMeasurable
    filter_upwards [] with X
    rw [Real.norm_eq_abs, abs_of_nonneg (hFle X).1]
    exact hFle X |>.2
  calc
    (∫ X, F X) ≤ ∫ X, AngleMix.numerator w D
        (fun i X => (S i X)^2) X := by
      apply integral_mono_ae hFI hnumI
      exact Filter.Eventually.of_forall fun X => (hFle X).2
    _ = ∑ i, w i*((P i)⁻¹) j j := hnumValue

end TriGauss
end
end Landau.Sharp
