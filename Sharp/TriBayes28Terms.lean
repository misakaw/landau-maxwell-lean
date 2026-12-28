module
public import Sharp.TriBayes28Regular
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes
open AngleMix

variable {n : ℕ} {w : Fin n → ℝ}
  {R : Fin n → Point3 → ℝ} {S : Fin n → Point3 → Point3}
  {T : Fin n → Point3 → ℝ}

def observedNegativeScore3 (w : Fin n → ℝ) (R : Fin n → Point3 → ℝ)
    (S : Fin n → Point3 → Point3) (X : Point3) : Point3 :=
  fun j => -AngleMix.posterior w R (fun i Y => S i Y j) X

def velocityScore3 (V : Fin n → Point3) (S : Fin n → Point3 → Point3)
    (i : Fin n) (X : Point3) : ℝ := dot3 (V i) (S i X)

def firstTerm3 (w : Fin n → ℝ) (R : Fin n → Point3 → ℝ)
    (V : Fin n → Point3) (S : Fin n → Point3 → Point3) (X : Point3) : ℝ :=
  AngleMix.numerator w R (fun i Y => dot3 (V i) (observedNegativeScore3 w R S Y)) X

def secondTerm3 (w : Fin n → ℝ) (R : Fin n → Point3 → ℝ)
    (V : Fin n → Point3) (S : Fin n → Point3 → Point3)
    (T : Fin n → Point3 → ℝ) (X : Point3) : ℝ :=
  AngleMix.numerator w R (fun i Y => T i Y * dot3 (V i) (observedNegativeScore3 w R S Y)) X

def thirdTerm3 (w : Fin n → ℝ) (R : Fin n → Point3 → ℝ)
    (V : Fin n → Point3) (S : Fin n → Point3 → Point3)
    (T : Fin n → Point3 → ℝ) (X : Point3) : ℝ :=
  AngleMix.jointPosteriorProduct w R T (velocityScore3 V S) X

private theorem mean_finset_sum_zero {ι : Type*} [Fintype ι] (s : Finset ι)
    (f : ι → Point3 → ℝ) (hf : ∀ i ∈ s, Mean volume 0 (f i)) :
    Mean volume 0 (fun X => ∑ i ∈ s, f i X) := by
  classical
  have hi : Integrable (fun X => ∑ i ∈ s, f i X) volume :=
    integrable_finsetSum s (fun i hi => (hf i hi).integrable)
  refine ⟨hi, ?_⟩
  rw [integral_finsetSum s (fun i hi => (hf i hi).integrable)]
  have hzero : (∑ i ∈ s, ∫ X, f i X ∂volume) = ∑ i ∈ s, (0:ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (hf i hi).value
  rw [hzero]
  simp

namespace Bayes
open TiltMixed

variable {R : Fin n → Point3 → ℝ} {S : Fin n → Point3 → Point3}
  {T : Fin n → Point3 → ℝ} {V : Fin n → Point3}

theorem smooth_dot3 {f : Point3 → Point3} (hf : ∀ j, ContDiff ℝ ∞ (fun X => f X j))
    (v : Point3) : ContDiff ℝ ∞ (fun X => dot3 v (f X)) :=
  ContDiff.sum fun j _ => contDiff_const.mul (hf j)

theorem Regular.sum3 (h : Regular w R S T) {f : Fin n → Point3 → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (AngleMix.numerator w R f) :=
  ContDiff.sum fun i _ => (contDiff_const.mul (h.smooth i)).mul (hf i)

theorem Regular.obs3 (h : Regular w R S T) (v : Point3) :
    ContDiff ℝ ∞ (fun X => dot3 v (observedNegativeScore3 w R S X)) := by
  apply smooth_dot3
  intro j
  simpa [observedNegativeScore3] using
    (post_smooth h.pos h.smooth (fun i => h.scoreSmooth i j)).neg

theorem Regular.vel3 (h : Regular w R S T) (v : Fin n → Point3) :
    ContDiff ℝ ∞ (AngleMix.posterior w R (fun i X => dot3 (v i) (S i X))) := by
  apply post_smooth h.pos h.smooth
  intro i
  exact smooth_dot3 (h.scoreSmooth i) (v i)

theorem Regular.grad_smooth3 (h : Regular w R S T) (v : Point3) :
    ContDiff ℝ ∞ (fun X => dot3 v (TriBayes.grad3 (AngleMix.posterior w R T) X)) := by
  apply smooth_dot3
  intro j
  exact smooth_D j (post_smooth h.pos h.smooth h.speedSmooth)

theorem ibp_component3 {ρ F : Point3 → ℝ} {σ : Point3 → Point3}
    (hr : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ F)
    (hs : ∀ j X, D j ρ X = -(ρ X * σ X j))
    (ht : HasGaussianEnvelope3 ρ) (hsb : ∀ j, HasPolynomialGrowth3 (fun X => σ X j) 1)
    (hfb : HasPolynomialGrowth3 F 2) (hdb : ∀ j, HasPolynomialGrowth3 (D j F) 3)
    (v : Point3) : Integrable (fun X => ρ X * dot3 v (TriBayes.grad3 F X)) ∧
      Mean volume 0 (fun X => ρ X * dot3 v (TriBayes.grad3 F X) - ρ X * dot3 v (σ X) * F X) := by
  have hcoord (j : Fin 3) := ibp_coordinate hr hf hs ht hsb hfb hdb j
  have hmean : Mean volume 0 (fun X => ∑ j, v j *
      (ρ X * D j F X - ρ X * σ X j * F X)) := by
    simpa using mean_finset_sum_zero (s:=Finset.univ)
      (f:=fun j X => v j * (ρ X * D j F X - ρ X * σ X j * F X))
      (fun j _ => by simpa using (hcoord j).2.scale (v j))
  have hleft : Integrable (fun X => ρ X * dot3 v (TriBayes.grad3 F X)) := by
    have hi := integrable_finsetSum Finset.univ (fun j _ => (hcoord j).1.const_mul (v j))
    apply hi.congr
    filter_upwards [] with X
    simp only [dot3, TriBayes.grad3]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  refine ⟨hleft,?_⟩
  apply hmean.congr
  intro X
  simp only [dot3, TriBayes.grad3]
  have hfirst : (∑ j, v j * (ρ X * D j F X)) =
      ρ X * (∑ j, v j * D j F X) := by
    calc
      (∑ j, v j * (ρ X * D j F X)) = ∑ j, ρ X * (v j * D j F X) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ρ X * (∑ j, v j * D j F X) := by rw [Finset.mul_sum]
  have hsecond : (∑ j, v j * (ρ X * σ X j * F X)) =
      ρ X * (∑ j, v j * σ X j) * F X := by
    calc
      (∑ j, v j * (ρ X * σ X j * F X)) = ∑ j, (ρ X * (v j * σ X j)) * F X := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (ρ X * (∑ j, v j * σ X j)) * F X := by
        rw [Finset.mul_sum, ← Finset.sum_mul]
      _ = ρ X * (∑ j, v j * σ X j) * F X := by rfl
  calc
    (∑ j, v j * (ρ X * D j F X - ρ X * σ X j * F X)) =
        (∑ j, v j * (ρ X * D j F X)) - (∑ j, v j * (ρ X * σ X j * F X)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = ρ X * (∑ j, v j * D j F X) - ρ X * (∑ j, v j * σ X j) * F X := by rw [hfirst,hsecond]

theorem Regular.parts3 (h : Regular w R S T) (V : Fin n → Point3) :
    Integrable (fun X => AngleMix.numerator w R
      (fun i Y => dot3 (V i) (TriBayes.grad3 (AngleMix.posterior w R T) Y)) X) ∧
      (∫ X, AngleMix.numerator w R
        (fun i Y => dot3 (V i) (TriBayes.grad3 (AngleMix.posterior w R T) Y)) X) =
      ∫ X, AngleMix.jointPosteriorProduct w R
        (fun i Y => dot3 (V i) (S i Y)) T X := by
  let F : Point3 → ℝ := AngleMix.posterior w R T
  have hFsm : ContDiff ℝ ∞ F := post_smooth h.pos h.smooth h.speedSmooth
  have hFgrowth (j : Fin 3) : HasPolynomialGrowth3 (fun X => D j F X) 3 := by
    simpa [F] using post_growth h.pos h.smooth h.speedSmooth h.gradient
      h.scoreBound h.speedBound h.speedDerivBound j
  have hgrowthL (i : Fin n) : HasPolynomialGrowth3
      (fun X => dot3 (V i) (TriBayes.grad3 F X)) 3 :=
    HasPolynomialGrowth3.dot (hf:=fun j => hFgrowth j)
  have hgrowthS (i : Fin n) : HasPolynomialGrowth3
      (fun X => dot3 (V i) (S i X) * F X) 3 :=
    (HasPolynomialGrowth3.dot (hf:=fun j => h.scoreBound i j)).mul
      (posterior_hasPolynomialGrowth3 w R T 2 h.pos h.speedBound)
  have hmeasL (i : Fin n) : AEStronglyMeasurable
      (fun X => R i X * dot3 (V i) (TriBayes.grad3 F X)) volume :=
    ((h.smooth i).mul (smooth_dot3 (fun j => smooth_D j hFsm) (V i))).continuous.aestronglyMeasurable
  have hmeasS (i : Fin n) : AEStronglyMeasurable
      (fun X => R i X * (dot3 (V i) (S i X) * F X)) volume :=
    ((h.smooth i).mul ((smooth_dot3 (h.scoreSmooth i) (V i)).mul hFsm)).continuous.aestronglyMeasurable
  have hL (i : Fin n) : Integrable
      (fun X => R i X * dot3 (V i) (TriBayes.grad3 F X)) volume :=
    integrable_product_of_envelope_growth3 (h.tail i) (hgrowthL i) (hmeasL i)
  have hS (i : Fin n) : Integrable
      (fun X => R i X * (dot3 (V i) (S i X) * F X)) volume :=
    integrable_product_of_envelope_growth3 (h.tail i) (hgrowthS i) (hmeasS i)
  have hleft : Integrable (fun X => AngleMix.numerator w R
      (fun i Y => dot3 (V i) (TriBayes.grad3 F Y)) X) volume :=
    integrable_numerator_of_envelopes3 h.tail hgrowthL hmeasL
  have hmix (i : Fin n) :
      (∫ X, R i X * dot3 (V i) (TriBayes.grad3 F X) ∂volume) =
      ∫ X, R i X * (dot3 (V i) (S i X) * F X) ∂volume := by
    have hi := ibp_component3 (h.smooth i) hFsm (fun j X => h.gradient i j X)
      (h.tail i) (fun j => h.scoreBound i j)
      (posterior_hasPolynomialGrowth3 w R T 2 h.pos h.speedBound)
      hFgrowth (V i)
    have hz := hi.2.value
    have hz' : (∫ X, R i X * dot3 (V i) (TriBayes.grad3 F X) -
        R i X * (dot3 (V i) (S i X) * F X) ∂volume) = 0 := by
      convert hz using 1
      congr 1
      funext X
      ring
    rw [integral_sub (hL i) (hS i)] at hz'
    linarith
  have heqL : (fun X => AngleMix.numerator w R
      (fun i Y => dot3 (V i) (TriBayes.grad3 F Y)) X) =
      fun X => ∑ i, w i * (R i X * dot3 (V i) (TriBayes.grad3 F X)) := by
    funext X
    simp only [AngleMix.numerator]
    congr 1
    funext i
    ring
  have heqS : (fun X => AngleMix.jointPosteriorProduct w R
      (fun i Y => dot3 (V i) (S i Y)) T X) =
      fun X => ∑ i, w i * (R i X * (dot3 (V i) (S i X) * F X)) := by
    funext X
    simp only [AngleMix.jointPosteriorProduct, F]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  refine ⟨hleft, ?_⟩
  rw [heqL, heqS]
  rw [integral_finsetSum Finset.univ (fun i _ => (hL i).const_mul (w i))]
  rw [integral_finsetSum Finset.univ (fun i _ => (hS i).const_mul (w i))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul, integral_const_mul, hmix i]

end Bayes
end TriBayes
end
end Landau.Sharp
