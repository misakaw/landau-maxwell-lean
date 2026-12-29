module
public import Sharp.Sway29Base
public import Sharp.Flex29GaussianRegular
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

variable {C P : Fin n → Mat d}

theorem Proper.pos (h : Proper w C) (Y : Fin n → Space d) (X : Space d) :
    0 < law w C Y X := gaussian_mixture_density_pos _ _ _ h.spd h.wt h.tot X

theorem Proper.regular (h : Proper w C) (Y : Fin n → Space d) :
    Flex.Regular w (kernel C Y) (field C Y)
      (fun i X => scoreQuadratic (C i) (Y i) 0 0 X) :=
  gaussianFamily_regularD w C Y 0 0 h.wt h.tot h.spd (fun _ => by
    change (0:(Mat d))ᵀ = 0
    exact Matrix.transpose_zero)

theorem zero_symmetric (i : Fin n) : ((0 : Fin n → (Mat d)) i).IsSymm :=
  Matrix.transpose_zero

theorem Proper.tang_regular (h : Proper w C) (Y V : Fin n → Space d)
    (hp : ∀ i, (P i).IsSymm) :
    Flex.Regular w (kernel C Y) (field C Y) (tang C Y V P) :=
  gaussianFamily_regularD w C Y V P h.wt h.tot h.spd hp

def back (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y H V : Fin n → Space d)
    (P : Fin n → (Mat d)) (X : Space d) :=
  secondTermD w (kernel C Y) H (field C Y) (tang C Y V P) X +
    thirdTermD w (kernel C Y) H (field C Y) (tang C Y V P) X

theorem Proper.back_mean (h : Proper w C) (Y H V : Fin n → Space d)
    (hp : ∀ i, (P i).IsSymm) :
    Mean volume (feedback w C Y H V P) (back w C Y H V P) := by
  have ht := Bayes.Regular.termsD (h.tang_regular Y V hp) H H
  exact ⟨ht.2.1.add ht.2.2,integral_add ht.2.1 ht.2.2⟩

theorem back_add (w : Fin n → ℝ) (C : Fin n → (Mat d))
    (Y H K V : Fin n → Space d) (P : Fin n → (Mat d)) (X : Space d) :
    back w C Y (H+K) V P X = back w C Y H V P X + back w C Y K V P X := by
  simp only [back,secondTermD,thirdTermD,jointPosteriorProduct,posterior,numerator,
    velocityScoreD,dotD,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib,add_div]
  ring

theorem Proper.feedback_add (h : Proper w C) (Y H K V : Fin n → Space d)
    (hp : ∀ i, (P i).IsSymm) :
    feedback w C Y (H+K) V P = feedback w C Y H V P + feedback w C Y K V P := by
  have ht := ((h.back_mean Y H V hp).add (h.back_mean Y K V hp)).congr
    (g:=back w C Y (H+K) V P) (fun X => (back_add _ _ _ _ _ _ _ X).symm)
  exact (h.back_mean Y (H+K) V hp).value.symm.trans ht.value

#print axioms Proper.feedback_add

end Sway
end
end Landau.Sharp
