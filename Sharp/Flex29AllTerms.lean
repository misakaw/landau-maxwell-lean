module
public import Sharp.Flex29Terms
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}
namespace Bayes
open AngleMix

variable {n : ℕ} {w : Fin n → ℝ}
  {R : Fin n → Space d → ℝ} {S : Fin n → Space d → Space d}
  {T : Fin n → Space d → ℝ}

theorem Regular.termsD (h : Regular w R S T) (V W : Fin n → Space d) :
    Integrable (firstTermD w R W S) volume ∧
    Integrable (secondTermD w R V S T) volume ∧
    Integrable (thirdTermD w R V S T) volume := by
  have hscore (j : Fin d) : HasPolynomialGrowthD
      (AngleMix.posterior w R (fun i X => S i X j)) 1 :=
    posterior_hasPolynomialGrowthD w R (fun i X => S i X j) 1 h.pos
      (fun i => h.scoreBound i j)
  have hobs (j : Fin d) : HasPolynomialGrowthD
      (fun X => observedNegativeScoreD w R S X j) 1 := by
    simpa [observedNegativeScoreD] using (hscore j).neg
  have hfirstGrowth (i : Fin n) : HasPolynomialGrowthD
      (fun X => dotD (W i) (observedNegativeScoreD w R S X)) 1 :=
    HasPolynomialGrowthD.dot (hf:=fun j => hobs j)
  have hvelGrowth (i : Fin n) : HasPolynomialGrowthD
      (fun X => velocityScoreD V S i X) 1 :=
    HasPolynomialGrowthD.dot (hf:=fun j => h.scoreBound i j)
  have hpostVel : HasPolynomialGrowthD
      (AngleMix.posterior w R (velocityScoreD V S)) 1 :=
    posterior_hasPolynomialGrowthD w R (velocityScoreD V S) 1 h.pos hvelGrowth
  have hsecondGrowth (i : Fin n) : HasPolynomialGrowthD
      (fun X => T i X * dotD (V i) (observedNegativeScoreD w R S X)) 3 :=
    (h.speedBound i).mul (HasPolynomialGrowthD.dot (hf:=fun j => hobs j))
  have hthirdGrowth (i : Fin n) : HasPolynomialGrowthD
      (fun X => T i X * AngleMix.posterior w R (velocityScoreD V S) X) 3 :=
    (h.speedBound i).mul hpostVel
  have hmeasFirst (i : Fin n) : AEStronglyMeasurable
      (fun X => R i X * dotD (W i) (observedNegativeScoreD w R S X)) volume :=
    ((h.smooth i).mul (Regular.obsD h (W i))).continuous.aestronglyMeasurable
  have hmeasSecond (i : Fin n) : AEStronglyMeasurable
      (fun X => R i X * (T i X * dotD (V i) (observedNegativeScoreD w R S X))) volume :=
    ((h.smooth i).mul ((h.speedSmooth i).mul (Regular.obsD h (V i)))).continuous.aestronglyMeasurable
  have hmeasThird (i : Fin n) : AEStronglyMeasurable
      (fun X => R i X * (T i X * AngleMix.posterior w R (velocityScoreD V S) X)) volume :=
    ((h.smooth i).mul ((h.speedSmooth i).mul (Regular.velD h V))).continuous.aestronglyMeasurable
  have hfirst : Integrable (firstTermD w R W S) volume := by
    change Integrable (AngleMix.numerator w R
      (fun i X => dotD (W i) (observedNegativeScoreD w R S X))) volume
    exact integrable_numerator_of_envelopesD h.tail hfirstGrowth hmeasFirst
  have hsecond : Integrable (secondTermD w R V S T) volume := by
    change Integrable (AngleMix.numerator w R
      (fun i X => T i X * dotD (V i) (observedNegativeScoreD w R S X))) volume
    exact integrable_numerator_of_envelopesD h.tail hsecondGrowth hmeasSecond
  have hthirdNum := integrable_numerator_of_envelopesD (w:=w) (R:=R)
    (f:=fun i X => T i X * AngleMix.posterior w R (velocityScoreD V S) X)
    (k:=3) h.tail hthirdGrowth hmeasThird
  have heq : thirdTermD w R V S T =
      AngleMix.numerator w R (fun i X => T i X * AngleMix.posterior w R
        (velocityScoreD V S) X) := by
    funext X
    simp only [thirdTermD, AngleMix.jointPosteriorProduct, AngleMix.numerator]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  exact ⟨hfirst,hsecond,heq.symm ▸ hthirdNum⟩

theorem Regular.point_integrableD (h : Regular w R S T) (V : Fin n → Space d) :
    Integrable (firstTermD w R V S) volume := (Regular.termsD h V V).1

theorem Regular.deriv_integrableD (h : Regular w R S T)
    (V Vdot : Fin n → Space d) :
    Integrable (fun X =>
      AngleMix.numerator w R (fun i Y => dotD (Vdot i) (observedNegativeScoreD w R S Y)) X +
      AngleMix.numerator w R (fun i Y => T i Y * dotD (V i) (observedNegativeScoreD w R S Y)) X +
      AngleMix.numerator w R
        (fun i Y => dotD (V i) (Flex.gradD (AngleMix.posterior w R T) Y)) X) volume := by
  have ht := Regular.termsD h V Vdot
  have hp := Regular.partsD h V
  have hthird : Integrable (fun X => AngleMix.numerator w R
      (fun i Y => dotD (V i) (Flex.gradD (AngleMix.posterior w R T) Y)) X) volume := hp.1
  change Integrable (firstTermD w R Vdot S + secondTermD w R V S T +
    (fun X => AngleMix.numerator w R
      (fun i Y => dotD (V i) (Flex.gradD (AngleMix.posterior w R T) Y)) X)) volume
  exact (ht.1.add ht.2.1).add hthird

end Bayes
end Flex
end
end Landau.Sharp
