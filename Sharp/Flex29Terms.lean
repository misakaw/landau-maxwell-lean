module
public import Sharp.Flex29Regular
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}
open AngleMix

variable {n : ℕ} {w : Fin n → ℝ}
  {R : Fin n → Space d → ℝ} {S : Fin n → Space d → Space d}
  {T : Fin n → Space d → ℝ}

def observedNegativeScoreD (w : Fin n → ℝ) (R : Fin n → Space d → ℝ)
    (S : Fin n → Space d → Space d) (X : Space d) : Space d :=
  fun j => -AngleMix.posterior w R (fun i Y => S i Y j) X

def velocityScoreD (V : Fin n → Space d) (S : Fin n → Space d → Space d)
    (i : Fin n) (X : Space d) : ℝ := dotD (V i) (S i X)

def firstTermD (w : Fin n → ℝ) (R : Fin n → Space d → ℝ)
    (V : Fin n → Space d) (S : Fin n → Space d → Space d) (X : Space d) : ℝ :=
  AngleMix.numerator w R (fun i Y => dotD (V i) (observedNegativeScoreD w R S Y)) X

def secondTermD (w : Fin n → ℝ) (R : Fin n → Space d → ℝ)
    (V : Fin n → Space d) (S : Fin n → Space d → Space d)
    (T : Fin n → Space d → ℝ) (X : Space d) : ℝ :=
  AngleMix.numerator w R (fun i Y => T i Y * dotD (V i) (observedNegativeScoreD w R S Y)) X

def thirdTermD (w : Fin n → ℝ) (R : Fin n → Space d → ℝ)
    (V : Fin n → Space d) (S : Fin n → Space d → Space d)
    (T : Fin n → Space d → ℝ) (X : Space d) : ℝ :=
  AngleMix.jointPosteriorProduct w R T (velocityScoreD V S) X

private theorem mean_finset_sum_zero {ι : Type*} [Fintype ι] (s : Finset ι)
    (f : ι → Space d → ℝ) (hf : ∀ i ∈ s, Mean volume 0 (f i)) :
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

variable {R : Fin n → Space d → ℝ} {S : Fin n → Space d → Space d}
  {T : Fin n → Space d → ℝ} {V : Fin n → Space d}

theorem smooth_dotD {f : Space d → Space d} (hf : ∀ j, ContDiff ℝ ∞ (fun X => f X j))
    (v : Space d) : ContDiff ℝ ∞ (fun X => dotD v (f X)) :=
  ContDiff.sum fun j _ => contDiff_const.mul (hf j)

theorem Regular.sumD (h : Regular w R S T) {f : Fin n → Space d → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (AngleMix.numerator w R f) :=
  ContDiff.sum fun i _ => (contDiff_const.mul (h.smooth i)).mul (hf i)

theorem Regular.obsD (h : Regular w R S T) (v : Space d) :
    ContDiff ℝ ∞ (fun X => dotD v (observedNegativeScoreD w R S X)) := by
  apply smooth_dotD
  intro j
  simpa [observedNegativeScoreD] using
    (post_smooth h.pos h.smooth (fun i => h.scoreSmooth i j)).neg

theorem Regular.velD (h : Regular w R S T) (v : Fin n → Space d) :
    ContDiff ℝ ∞ (AngleMix.posterior w R (fun i X => dotD (v i) (S i X))) := by
  apply post_smooth h.pos h.smooth
  intro i
  exact smooth_dotD (h.scoreSmooth i) (v i)

theorem Regular.grad_smoothD (h : Regular w R S T) (v : Space d) :
    ContDiff ℝ ∞ (fun X => dotD v (Flex.gradD (AngleMix.posterior w R T) X)) := by
  apply smooth_dotD
  intro j
  exact smooth_D j (post_smooth h.pos h.smooth h.speedSmooth)

theorem ibp_componentD {ρ F : Space d → ℝ} {σ : Space d → Space d}
    (hr : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ F)
    (hs : ∀ j X, D j ρ X = -(ρ X * σ X j))
    (ht : HasGaussianEnvelopeD ρ) (hsb : ∀ j, HasPolynomialGrowthD (fun X => σ X j) 1)
    (hfb : HasPolynomialGrowthD F 2) (hdb : ∀ j, HasPolynomialGrowthD (D j F) 3)
    (v : Space d) : Integrable (fun X => ρ X * dotD v (Flex.gradD F X)) ∧
      Mean volume 0 (fun X => ρ X * dotD v (Flex.gradD F X) - ρ X * dotD v (σ X) * F X) := by
  have hcoord (j : Fin d) := ibp_coordinate hr hf hs ht hsb hfb hdb j
  have hmean : Mean volume 0 (fun X => ∑ j, v j *
      (ρ X * D j F X - ρ X * σ X j * F X)) := by
    simpa using mean_finset_sum_zero (s:=Finset.univ)
      (f:=fun j X => v j * (ρ X * D j F X - ρ X * σ X j * F X))
      (fun j _ => by simpa using (hcoord j).2.scale (v j))
  have hleft : Integrable (fun X => ρ X * dotD v (Flex.gradD F X)) := by
    have hi := integrable_finsetSum Finset.univ (fun j _ => (hcoord j).1.const_mul (v j))
    apply hi.congr
    filter_upwards [] with X
    simp only [dotD, Flex.gradD]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  refine ⟨hleft,?_⟩
  apply hmean.congr
  intro X
  simp only [dotD, Flex.gradD]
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

theorem Regular.partsD (h : Regular w R S T) (V : Fin n → Space d) :
    Integrable (fun X => AngleMix.numerator w R
      (fun i Y => dotD (V i) (Flex.gradD (AngleMix.posterior w R T) Y)) X) ∧
      (∫ X, AngleMix.numerator w R
        (fun i Y => dotD (V i) (Flex.gradD (AngleMix.posterior w R T) Y)) X) =
      ∫ X, AngleMix.jointPosteriorProduct w R
        (fun i Y => dotD (V i) (S i Y)) T X := by
  let F : Space d → ℝ := AngleMix.posterior w R T
  have hFsm : ContDiff ℝ ∞ F := post_smooth h.pos h.smooth h.speedSmooth
  have hFgrowth (j : Fin d) : HasPolynomialGrowthD (fun X => D j F X) 3 := by
    simpa [F] using post_growth h.pos h.smooth h.speedSmooth h.gradient
      h.scoreBound h.speedBound h.speedDerivBound j
  have hgrowthL (i : Fin n) : HasPolynomialGrowthD
      (fun X => dotD (V i) (Flex.gradD F X)) 3 :=
    HasPolynomialGrowthD.dot (hf:=fun j => hFgrowth j)
  have hgrowthS (i : Fin n) : HasPolynomialGrowthD
      (fun X => dotD (V i) (S i X) * F X) 3 :=
    (HasPolynomialGrowthD.dot (hf:=fun j => h.scoreBound i j)).mul
      (posterior_hasPolynomialGrowthD w R T 2 h.pos h.speedBound)
  have hmeasL (i : Fin n) : AEStronglyMeasurable
      (fun X => R i X * dotD (V i) (Flex.gradD F X)) volume :=
    ((h.smooth i).mul (smooth_dotD (fun j => smooth_D j hFsm) (V i))).continuous.aestronglyMeasurable
  have hmeasS (i : Fin n) : AEStronglyMeasurable
      (fun X => R i X * (dotD (V i) (S i X) * F X)) volume :=
    ((h.smooth i).mul ((smooth_dotD (h.scoreSmooth i) (V i)).mul hFsm)).continuous.aestronglyMeasurable
  have hL (i : Fin n) : Integrable
      (fun X => R i X * dotD (V i) (Flex.gradD F X)) volume :=
    integrable_product_of_envelope_growthD (h.tail i) (hgrowthL i) (hmeasL i)
  have hS (i : Fin n) : Integrable
      (fun X => R i X * (dotD (V i) (S i X) * F X)) volume :=
    integrable_product_of_envelope_growthD (h.tail i) (hgrowthS i) (hmeasS i)
  have hleft : Integrable (fun X => AngleMix.numerator w R
      (fun i Y => dotD (V i) (Flex.gradD F Y)) X) volume :=
    integrable_numerator_of_envelopesD h.tail hgrowthL hmeasL
  have hmix (i : Fin n) :
      (∫ X, R i X * dotD (V i) (Flex.gradD F X) ∂volume) =
      ∫ X, R i X * (dotD (V i) (S i X) * F X) ∂volume := by
    have hi := ibp_componentD (h.smooth i) hFsm (fun j X => h.gradient i j X)
      (h.tail i) (fun j => h.scoreBound i j)
      (posterior_hasPolynomialGrowthD w R T 2 h.pos h.speedBound)
      hFgrowth (V i)
    have hz := hi.2.value
    have hz' : (∫ X, R i X * dotD (V i) (Flex.gradD F X) -
        R i X * (dotD (V i) (S i X) * F X) ∂volume) = 0 := by
      convert hz using 1
      congr 1
      funext X
      ring
    rw [integral_sub (hL i) (hS i)] at hz'
    linarith
  have heqL : (fun X => AngleMix.numerator w R
      (fun i Y => dotD (V i) (Flex.gradD F Y)) X) =
      fun X => ∑ i, w i * (R i X * dotD (V i) (Flex.gradD F X)) := by
    funext X
    simp only [AngleMix.numerator]
    congr 1
    funext i
    ring
  have heqS : (fun X => AngleMix.jointPosteriorProduct w R
      (fun i Y => dotD (V i) (S i Y)) T X) =
      fun X => ∑ i, w i * (R i X * (dotD (V i) (S i X) * F X)) := by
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
end Flex
end
end Landau.Sharp
