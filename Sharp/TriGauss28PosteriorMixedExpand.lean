module
public import Sharp.TriGauss28PosteriorMixedFeedback
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace TriGauss

def feedbackNoise3 {n : ℕ} (w : Fin n → ℝ) (R : Fin n → TriBayes.Point3 → ℝ)
    (H : Fin n → TriBayes.Point3) (S : Fin n → TriBayes.Point3 → TriBayes.Point3)
    (i : Fin n) (X : TriBayes.Point3) : ℝ :=
  ∑ j : Fin 3, TiltMixed.noise w R
    (fun k _ => H k j) (fun k Z => S k Z j) i X

theorem posterior_sum3 {n : ℕ} (w : Fin n → ℝ) (R : Fin n → TriBayes.Point3 → ℝ)
    (f : Fin 3 → Fin n → TriBayes.Point3 → ℝ) (X : TriBayes.Point3) :
    AngleMix.posterior w R (fun i Z => ∑ j : Fin 3, f j i Z) X =
      ∑ j : Fin 3, AngleMix.posterior w R (f j) X := by
  rw [AngleMix.posterior_eq_sum_weights]
  calc
    (∑ i, AngleMix.posteriorWeight w R i X * (∑ j : Fin 3, f j i X)) =
        ∑ i, ∑ j : Fin 3, AngleMix.posteriorWeight w R i X*f j i X := by
          congr 1
          ext i
          rw [Finset.mul_sum]
    _ = ∑ j : Fin 3, ∑ i, AngleMix.posteriorWeight w R i X*f j i X :=
          Finset.sum_comm
    _ = ∑ j : Fin 3, AngleMix.posterior w R (f j) X := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [AngleMix.posterior_eq_sum_weights]

theorem feedbackNoise3_eq {n : ℕ} (w : Fin n → ℝ)
    (R : Fin n → TriBayes.Point3 → ℝ) (H : Fin n → TriBayes.Point3)
    (S : Fin n → TriBayes.Point3 → TriBayes.Point3) (i : Fin n) (X : TriBayes.Point3) :
    feedbackNoise3 w R H S i X =
      TriBayes.dot3 (H i) (TriBayes.observedNegativeScore3 w R S X) +
        AngleMix.posterior w R (TriBayes.velocityScore3 H S) X := by
  unfold feedbackNoise3 TiltMixed.noise TiltMixed.obs
  rw [Finset.sum_add_distrib]
  rw [← posterior_sum3 w R (fun j k Z => H k j*S k Z j) X]
  have hv : (fun k Z => ∑ j : Fin 3, H k j*S k Z j) =
      TriBayes.velocityScore3 H S := by
    funext k Z
    rfl
  rw [hv]
  simp [TriBayes.dot3, TriBayes.observedNegativeScore3]


end TriGauss
end
end Landau.Sharp
