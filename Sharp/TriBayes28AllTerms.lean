module
public import Sharp.TriBayes28Terms
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes
namespace Bayes
open AngleMix

variable {n : ℕ} {w : Fin n → ℝ}
  {R : Fin n → Point3 → ℝ} {S : Fin n → Point3 → Point3}
  {T : Fin n → Point3 → ℝ}

theorem Regular.terms3 (h : Regular w R S T) (V W : Fin n → Point3) :
    Integrable (firstTerm3 w R W S) volume ∧
    Integrable (secondTerm3 w R V S T) volume ∧
    Integrable (thirdTerm3 w R V S T) volume := by
  have hscore (j : Fin 3) : HasPolynomialGrowth3
      (AngleMix.posterior w R (fun i X => S i X j)) 1 :=
    posterior_hasPolynomialGrowth3 w R (fun i X => S i X j) 1 h.pos
      (fun i => h.scoreBound i j)
  have hobs (j : Fin 3) : HasPolynomialGrowth3
      (fun X => observedNegativeScore3 w R S X j) 1 := by
    simpa [observedNegativeScore3] using (hscore j).neg
  have hfirstGrowth (i : Fin n) : HasPolynomialGrowth3
      (fun X => dot3 (W i) (observedNegativeScore3 w R S X)) 1 :=
    HasPolynomialGrowth3.dot (hf:=fun j => hobs j)
  have hvelGrowth (i : Fin n) : HasPolynomialGrowth3
      (fun X => velocityScore3 V S i X) 1 :=
    HasPolynomialGrowth3.dot (hf:=fun j => h.scoreBound i j)
  have hpostVel : HasPolynomialGrowth3
      (AngleMix.posterior w R (velocityScore3 V S)) 1 :=
    posterior_hasPolynomialGrowth3 w R (velocityScore3 V S) 1 h.pos hvelGrowth
  have hsecondGrowth (i : Fin n) : HasPolynomialGrowth3
      (fun X => T i X * dot3 (V i) (observedNegativeScore3 w R S X)) 3 :=
    (h.speedBound i).mul (HasPolynomialGrowth3.dot (hf:=fun j => hobs j))
  have hthirdGrowth (i : Fin n) : HasPolynomialGrowth3
      (fun X => T i X * AngleMix.posterior w R (velocityScore3 V S) X) 3 :=
    (h.speedBound i).mul hpostVel
  have hmeasFirst (i : Fin n) : AEStronglyMeasurable
      (fun X => R i X * dot3 (W i) (observedNegativeScore3 w R S X)) volume :=
    ((h.smooth i).mul (Regular.obs3 h (W i))).continuous.aestronglyMeasurable
  have hmeasSecond (i : Fin n) : AEStronglyMeasurable
      (fun X => R i X * (T i X * dot3 (V i) (observedNegativeScore3 w R S X))) volume :=
    ((h.smooth i).mul ((h.speedSmooth i).mul (Regular.obs3 h (V i)))).continuous.aestronglyMeasurable
  have hmeasThird (i : Fin n) : AEStronglyMeasurable
      (fun X => R i X * (T i X * AngleMix.posterior w R (velocityScore3 V S) X)) volume :=
    ((h.smooth i).mul ((h.speedSmooth i).mul (Regular.vel3 h V))).continuous.aestronglyMeasurable
  have hfirst : Integrable (firstTerm3 w R W S) volume := by
    change Integrable (AngleMix.numerator w R
      (fun i X => dot3 (W i) (observedNegativeScore3 w R S X))) volume
    exact integrable_numerator_of_envelopes3 h.tail hfirstGrowth hmeasFirst
  have hsecond : Integrable (secondTerm3 w R V S T) volume := by
    change Integrable (AngleMix.numerator w R
      (fun i X => T i X * dot3 (V i) (observedNegativeScore3 w R S X))) volume
    exact integrable_numerator_of_envelopes3 h.tail hsecondGrowth hmeasSecond
  have hthirdNum := integrable_numerator_of_envelopes3 (w:=w) (R:=R)
    (f:=fun i X => T i X * AngleMix.posterior w R (velocityScore3 V S) X)
    (k:=3) h.tail hthirdGrowth hmeasThird
  have heq : thirdTerm3 w R V S T =
      AngleMix.numerator w R (fun i X => T i X * AngleMix.posterior w R
        (velocityScore3 V S) X) := by
    funext X
    simp only [thirdTerm3, AngleMix.jointPosteriorProduct, AngleMix.numerator]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  exact ⟨hfirst,hsecond,heq.symm ▸ hthirdNum⟩

theorem Regular.point_integrable3 (h : Regular w R S T) (V : Fin n → Point3) :
    Integrable (firstTerm3 w R V S) volume := (Regular.terms3 h V V).1

theorem Regular.deriv_integrable3 (h : Regular w R S T)
    (V Vdot : Fin n → Point3) :
    Integrable (fun X =>
      AngleMix.numerator w R (fun i Y => dot3 (Vdot i) (observedNegativeScore3 w R S Y)) X +
      AngleMix.numerator w R (fun i Y => T i Y * dot3 (V i) (observedNegativeScore3 w R S Y)) X +
      AngleMix.numerator w R
        (fun i Y => dot3 (V i) (TriBayes.grad3 (AngleMix.posterior w R T) Y)) X) volume := by
  have ht := Regular.terms3 h V Vdot
  have hp := Regular.parts3 h V
  have hthird : Integrable (fun X => AngleMix.numerator w R
      (fun i Y => dot3 (V i) (TriBayes.grad3 (AngleMix.posterior w R T) Y)) X) volume := hp.1
  change Integrable (firstTerm3 w R Vdot S + secondTerm3 w R V S T +
    (fun X => AngleMix.numerator w R
      (fun i Y => dot3 (V i) (TriBayes.grad3 (AngleMix.posterior w R T) Y)) X)) volume
  exact (ht.1.add ht.2.1).add hthird

end Bayes
end TriBayes
end
end Landau.Sharp
