module
public import Sharp.Flex29Core
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}

theorem contDiff_coordinateGradientD {f : Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ∀ x j, HasDerivAt (fun y => f (Function.update x j y)) (D j f x) (x j) := by
  intro x j
  have hline : HasDerivAt (fun y => x+(y-x j) • e j) (e j) (x j) := by
    simpa using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const (e j)).const_add x
  have hxline : x+(x j-x j) • e j=x := by simp
  have hAt := (hf.differentiable (by simp) x).hasFDerivAt
  have hAt' : HasFDerivAt f (fderiv ℝ f x) (x+(x j-x j) • e j) := by
    rw [hxline]
    exact hAt
  have hcomp := hAt'.comp (x j) hline
  have hComp : HasDerivAt (fun y => f (x+(y-x j) • e j)) (D j f x) (x j) := by
    simpa [Function.comp_def, Landau.Velocity.D] using hcomp.hasDerivAt
  have hpath : (fun y => Function.update x j y) = (fun y => x+(y-x j) • e j) := by
    funext y
    ext k
    by_cases hkj : k=j
    · subst k
      simp [e]
    · have hjk : j≠k := Ne.symm hkj
      simp [hkj,hjk,e]
  have hfun : (fun y => f (Function.update x j y)) = (fun y => f (x+(y-x j) • e j)) :=
    congrArg (fun F => f ∘ F) hpath
  exact hComp.congr_of_eventuallyEq
    (Eventually.of_forall fun y => congrFun hfun y)

namespace Bayes

variable {n : ℕ} {w : Fin n → ℝ}
  {R : Fin n → Space d → ℝ} {S : Fin n → Space d → Space d} {T : Fin n → Space d → ℝ}

theorem post_smooth (hp : ∀ X, TiltMixed.Positive w R X)
    (hr : ∀ i, ContDiff ℝ ∞ (R i)) (ht : ∀ i, ContDiff ℝ ∞ (T i)) :
    ContDiff ℝ ∞ (AngleMix.posterior w R T) := by
  unfold AngleMix.posterior
  apply ContDiff.div
  · exact ContDiff.sum fun i _ => (contDiff_const.mul (hr i)).mul (ht i)
  · exact ContDiff.sum fun i _ => contDiff_const.mul (hr i)
  · intro X
    exact (hp X).pos.ne'

theorem post_gradient (hp : ∀ X, TiltMixed.Positive w R X)
    (hr : ∀ i, ContDiff ℝ ∞ (R i)) (ht : ∀ i, ContDiff ℝ ∞ (T i))
    (hs : ∀ i j X, D j (R i) X = -(R i X*S i X j)) (j : Fin d) (X : Space d) :
    D j (AngleMix.posterior w R T) X =
      AngleMix.posterior w R (fun i => D j (T i)) X
      + AngleMix.posterior w R (fun i Z => -S i Z j*T i Z) X
      - AngleMix.posterior w R (fun i Z => -S i Z j) X * AngleMix.posterior w R T X := by
  let A : ℝ → Fin n → Space d → ℝ := fun q i Z => R i (Function.update Z j q)
  let B : ℝ → Fin n → Space d → ℝ := fun q i Z => T i (Function.update Z j q)
  let U : Fin n → Space d → ℝ := fun i Z => -S i Z j
  have ha : AngleMix.density w (A (X j)) X ≠ 0 := by
    simpa [AngleMix.density,A] using (hp X).pos.ne'
  have hda (i : Fin n) : HasDerivAt (fun q => A q i X) (A (X j) i X*U i X) (X j) := by
    have h := contDiff_coordinateGradientD (hr i) X j
    change HasDerivAt _ (D j (R i) X) _ at h
    rw [hs] at h
    simpa [A,U] using h
  have hdb (i : Fin n) : HasDerivAt (fun q => B q i X) (D j (T i) X) (X j) :=
    contDiff_coordinateGradientD (ht i) X j
  have hh := AngleMix.posterior_hasDerivAt_of_component w A B
    (fun i Z => D j (T i) Z) U (X j) X ha hda hdb
  have h := contDiff_coordinateGradientD (post_smooth hp hr ht) X j
  have he := h.unique hh
  simpa [AngleMix.posterior,AngleMix.numerator,AngleMix.density,A,B,U] using he

theorem post_growth (hp : ∀ X, TiltMixed.Positive w R X)
    (hr : ∀ i, ContDiff ℝ ∞ (R i)) (ht : ∀ i, ContDiff ℝ ∞ (T i))
    (hs : ∀ i j X, D j (R i) X = -(R i X*S i X j))
    (hsb : ∀ i j, HasPolynomialGrowthD (fun X => S i X j) 1)
    (htb : ∀ i, HasPolynomialGrowthD (T i) 2)
    (hdb : ∀ i j, HasPolynomialGrowthD (D j (T i)) 3) (j : Fin d) :
    HasPolynomialGrowthD (D j (AngleMix.posterior w R T)) 3 := by
  have h₀ := posterior_hasPolynomialGrowthD w R (fun i => D j (T i)) 3 hp
    (fun i => hdb i j)
  have h₁ := posterior_hasPolynomialGrowthD w R (fun i X => -S i X j*T i X) 3 hp
    (fun i => (hsb i j).neg.mul (htb i))
  have h₂ := (posterior_hasPolynomialGrowthD w R (fun i X => -S i X j) 1 hp
    (fun i => (hsb i j).neg)).mul (posterior_hasPolynomialGrowthD w R T 2 hp htb)
  rw [show D j (AngleMix.posterior w R T) = _ from funext (post_gradient hp hr ht hs j)]
  simp only [sub_eq_add_neg]
  exact (h₀.add h₁).add h₂.neg

end Bayes

variable {n : ℕ}

structure Regular (w : Fin n → ℝ) (R : Fin n → Space d → ℝ)
    (S : Fin n → Space d → Space d) (T : Fin n → Space d → ℝ) : Prop where
  pos : ∀ X, TiltMixed.Positive w R X
  smooth : ∀ i, ContDiff ℝ ∞ (R i)
  tail : ∀ i, HasGaussianEnvelopeD (R i)
  scoreSmooth : ∀ i j, ContDiff ℝ ∞ (fun X => S i X j)
  scoreBound : ∀ i j, HasPolynomialGrowthD (fun X => S i X j) 1
  speedSmooth : ∀ i, ContDiff ℝ ∞ (T i)
  speedBound : ∀ i, HasPolynomialGrowthD (T i) 2
  gradient : ∀ i j X, D j (R i) X = -(R i X*S i X j)
  speedDerivBound : ∀ i j, HasPolynomialGrowthD (D j (T i)) 3

namespace Bayes

variable {ρ F : Space d → ℝ} {σ : Space d → Space d}

theorem ibp_coordinate (hr : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ F)
    (hs : ∀ j X, D j ρ X = -(ρ X*σ X j))
    (ht : HasGaussianEnvelopeD ρ) (hsb : ∀ j, HasPolynomialGrowthD (fun X => σ X j) 1)
    (hfb : HasPolynomialGrowthD F 2) (hdb : ∀ j, HasPolynomialGrowthD (D j F) 3)
    (j : Fin d) : Integrable (fun X => ρ X*D j F X) ∧
      Mean volume 0 (fun X => ρ X*D j F X-ρ X*σ X j*F X) := by
  have h₀ := integrable_product_of_envelope_growthD ht hfb
    (hr.mul hf).continuous.aestronglyMeasurable
  have h₁ := integrable_product_of_envelope_growthD ht (hdb j)
    (hr.mul (smooth_D j hf)).continuous.aestronglyMeasurable
  have hid : (fun X => ρ X*σ X j*F X) = fun X => -(D j ρ X)*F X := by
    funext X
    rw [hs,neg_neg]
  have h₂ : Integrable (fun X => ρ X*σ X j*F X) := by
    have hm : AEStronglyMeasurable (fun X => ρ X*σ X j*F X) volume := by
      rw [hid]
      exact ((smooth_D j hr).neg.mul hf).continuous.aestronglyMeasurable
    simp only [mul_assoc] at hm ⊢
    exact integrable_product_of_envelope_growthD ht ((hsb j).mul hfb) hm
  have hd : (fun X => ρ X*D j F X-ρ X*σ X j*F X) = D j (fun X => ρ X*F X) := by
    funext X
    rw [D_mul j X hr hf,hs]
    ring
  refine ⟨h₁,?_⟩
  have hi : Integrable (D j (fun X => ρ X*F X)) := hd ▸ h₁.sub h₂
  rw [hd]
  exact ⟨hi,(vanish_D j (hr.mul hf) h₀).integral_zero hi⟩

end Bayes

end Flex

end
end Landau.Sharp
