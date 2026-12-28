module
public import Sharp.Arc28Boundary
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

namespace Bayes

variable {n : ℕ} {w : Fin n → ℝ} {R T : Fin n → Point2 → ℝ} {S : Fin n → Point2 → Point2}

theorem ibp (hp : ∀ X, TiltMixed.Positive w R X)
    (hr : ∀ i, ContDiff ℝ ∞ (R i)) (ht : ∀ i, ContDiff ℝ ∞ (T i))
    (hs : ∀ i j X, D j (R i) X = -(R i X * S i X j))
    (he : ∀ i, HasGaussianEnvelope (R i))
    (hsb : ∀ i j, HasPolynomialGrowth (fun X => S i X j) 1)
    (htb : ∀ i, HasPolynomialGrowth (T i) 2)
    (hdb : ∀ i j, HasPolynomialGrowth (D j (T i)) 3) (V : Fin n → Point2) :
    Integrable (numerator w R (fun i X => dot2 (V i) (grad (posterior w R T) X))) ∧
    (∫ X, numerator w R (fun i Z => dot2 (V i) (grad (posterior w R T) Z)) X) =
      ∫ X, jointPosteriorProduct w R (fun i Z => dot2 (V i) (S i Z)) T X := by
  let F := posterior w R T
  have hc (i : Fin n) := ibp_component (hr i) (post_smooth hp hr ht) (hs i) (he i) (hsb i)
    (posterior_hasPolynomialGrowth w R T 2 hp htb) (post_growth hp hr ht hs hsb htb hdb) (V i)
  have hi : Integrable (numerator w R (fun i X => dot2 (V i) (grad F X))) := by
    have h := integrable_finsetSum Finset.univ (fun i _ => (hc i).1.const_mul (w i))
    apply h.congr
    filter_upwards [] with X
    simp only [numerator,F,mul_assoc]
  have hz := Mean.univ fun i => (hc i).2.scale (w i)
  have hl : Mean volume 0
      (fun X => numerator w R (fun i Z => dot2 (V i) (grad F Z)) X -
        jointPosteriorProduct w R (fun i Z => dot2 (V i) (S i Z)) T X) := by
    refine (hz.change_value (by simp)).congr fun X => ?_
    simp only [numerator,jointPosteriorProduct,F,mul_sub,Finset.sum_sub_distrib,mul_assoc]
  refine ⟨hi,?_⟩
  have hq : Integrable (jointPosteriorProduct w R (fun i Z => dot2 (V i) (S i Z)) T) := by
    apply (hi.sub hl.integrable).congr
    filter_upwards [] with X
    exact sub_sub_cancel _ _
  exact sub_eq_zero.mp ((integral_sub hi hq).symm.trans hl.value)

#print axioms ibp

end Bayes

end Arc

end
end Landau.Sharp
