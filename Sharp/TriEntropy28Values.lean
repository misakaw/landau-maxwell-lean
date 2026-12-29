module
public import Sharp.TriEntropy28Price
public import Sharp.TriEntropy28Masks
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

variable {C P : Fin n → TriGauss.Mat} {Y H V : Fin n → Point3}

/-- The two terms coming from differentiating the law and its observed score. -/
def feedback (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y H V : Fin n → Point3)
    (P : Fin n → TriGauss.Mat) :=
  (∫ X, secondTerm3 w (kernel C Y) H (field C Y) (tang C Y V P) X) +
    (∫ X, thirdTerm3 w (kernel C Y) H (field C Y) (tang C Y V P) X)

/-- The observed score is held fixed in the angular integration by parts. -/
def bias (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y H V : Fin n → Point3) :=
  ∫ X, secondTerm3 w (kernel C Y) H (field C Y) (tang C Y V 0) X

theorem zero_symmetric (i : Fin n) : ((0 : Fin n → TriGauss.Mat) i).IsSymm :=
  Matrix.transpose_zero

theorem Proper.tang_regular (h : Proper w C) (Y V : Fin n → Point3)
    (hp : ∀ i, (P i).IsSymm) :
    TriBayes.Regular w (kernel C Y) (field C Y) (tang C Y V P) :=
  gaussianFamily_regular3 w C Y V P h.wt h.tot h.spd hp

def back (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y H V : Fin n → Point3)
    (P : Fin n → TriGauss.Mat) (X : Point3) :=
  secondTerm3 w (kernel C Y) H (field C Y) (tang C Y V P) X +
    thirdTerm3 w (kernel C Y) H (field C Y) (tang C Y V P) X

theorem Proper.back_mean (h : Proper w C) (Y H V : Fin n → Point3)
    (hp : ∀ i, (P i).IsSymm) :
    Mean volume (feedback w C Y H V P) (back w C Y H V P) := by
  have ht := Bayes.Regular.terms3 (h.tang_regular Y V hp) H H
  exact ⟨ht.2.1.add ht.2.2,integral_add ht.2.1 ht.2.2⟩

theorem back_add (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat)
    (Y H K V : Fin n → Point3) (P : Fin n → TriGauss.Mat) (X : Point3) :
    back w C Y (H+K) V P X = back w C Y H V P X + back w C Y K V P X := by
  simp only [back,secondTerm3,thirdTerm3,jointPosteriorProduct,posterior,numerator,
    velocityScore3,dot3,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib,add_div]
  ring

theorem Proper.feedback_add (h : Proper w C) (Y H K V : Fin n → Point3)
    (hp : ∀ i, (P i).IsSymm) :
    feedback w C Y (H+K) V P = feedback w C Y H V P + feedback w C Y K V P := by
  have ht := ((h.back_mean Y H V hp).add (h.back_mean Y K V hp)).congr
    (g:=back w C Y (H+K) V P) (fun X => (back_add _ _ _ _ _ _ _ X).symm)
  exact (h.back_mean Y (H+K) V hp).value.symm.trans ht.value

theorem Proper.feedback_split (h : Proper w C) (Y H V : Fin n → Point3)
    (hp : ∀ i, (P i).IsSymm) :
    feedback w C Y H V P = feedback w C Y (hotOnly H) V P +
      feedback w C Y (coldOnly H) V P := by
  rw [← h.feedback_add Y _ _ V hp,split_velocity]

#print axioms Proper.feedback_split
#print axioms Proper.tang_regular

end TriEntropy
end
end Landau.Sharp
