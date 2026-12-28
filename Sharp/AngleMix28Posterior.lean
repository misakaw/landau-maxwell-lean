module
public import Sharp.ShiftJet28
@[expose] public section
namespace Landau.Sharp
open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AngleMix

variable {n : ℕ} {X : Type*}

/-- The marginal density of a finite mixture. The weights need not be normalized
for the algebraic lemmas below; normalization is supplied by concrete models. -/
def density (w : Fin n → ℝ) (r : Fin n → X → ℝ) (x : X) : ℝ :=
  ∑ i, w i * r i x

/-- The unnormalized posterior numerator for a label-dependent observable. -/
def numerator (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (f : Fin n → X → ℝ) (x : X) : ℝ :=
  ∑ i, w i * r i x * f i x

/-- Bayes' posterior expectation of a label-dependent observable at `x`. -/
def posterior (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (f : Fin n → X → ℝ) (x : X) : ℝ :=
  numerator w r f x / density w r x

/-- Posterior probability of a label in a finite mixture. -/
def posteriorWeight (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (i : Fin n) (x : X) : ℝ :=
  w i * r i x / density w r x

/-- Joint label-observation averaging of `f` times the posterior expectation of
`g`, at a fixed observation. -/
def jointPosteriorProduct (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (f g : Fin n → X → ℝ) (x : X) : ℝ :=
  ∑ i, (w i * r i x * f i x) * posterior w r g x

theorem posterior_eq_sum_weights (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (f : Fin n → X → ℝ) (x : X) :
    posterior w r f x = ∑ i, posteriorWeight w r i x * f i x := by
  unfold posterior numerator posteriorWeight density
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]

theorem posteriorWeight_sum (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (x : X) (hd : density w r x ≠ 0) :
    (∑ i, posteriorWeight w r i x) = 1 := by
  unfold posteriorWeight density at *
  rw [← Finset.sum_div, div_self hd]

theorem reconstruct_numerator (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (f : Fin n → X → ℝ) (x : X) (hd : density w r x ≠ 0) :
    density w r x * posterior w r f x = numerator w r f x := by
  rw [posterior]
  exact mul_div_cancel₀ _ hd

/-- Finite Bayes disintegration for a product with a posterior conditional
expectation. This is the pointwise identity behind the mixed score term. -/
theorem jointPosteriorProduct_eq (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (f g : Fin n → X → ℝ) (x : X) (hd : density w r x ≠ 0) :
    jointPosteriorProduct w r f g x =
      density w r x * posterior w r f x * posterior w r g x := by
  unfold jointPosteriorProduct
  calc
    (∑ i, (w i * r i x * f i x) * posterior w r g x) =
        numerator w r f x * posterior w r g x := by
          unfold numerator
          rw [← Finset.sum_mul]
    _ = density w r x * posterior w r f x * posterior w r g x := by
          rw [reconstruct_numerator w r f x hd]

/-- Bayes' finite-mixture identity makes the joint average with one posterior
factor symmetric in the two label observables. -/
theorem jointPosteriorProduct_comm (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (f g : Fin n → X → ℝ) (x : X) (hd : density w r x ≠ 0) :
    jointPosteriorProduct w r f g x = jointPosteriorProduct w r g f x := by
  calc
    jointPosteriorProduct w r f g x =
        density w r x * posterior w r f x * posterior w r g x :=
      jointPosteriorProduct_eq w r f g x hd
    _ = density w r x * posterior w r g x * posterior w r f x := by ring
    _ = jointPosteriorProduct w r g f x :=
      (jointPosteriorProduct_eq w r g f x hd).symm

/-- Integrating the pointwise finite-mixture disintegration gives the equality
between joint averaging and marginal averaging of the two posterior means. -/
theorem integral_jointPosteriorProduct_eq
    [MeasurableSpace X] (μ : Measure X)
    (w : Fin n → ℝ) (r : Fin n → X → ℝ) (f g : Fin n → X → ℝ)
    (hd : ∀ x, density w r x ≠ 0) :
    (∫ x, jointPosteriorProduct w r f g x ∂μ) =
      ∫ x, density w r x * posterior w r f x * posterior w r g x ∂μ := by
  apply integral_congr_ae
  filter_upwards [] with x
  exact jointPosteriorProduct_eq w r f g x (hd x)

/-- The one-observable version of finite Bayes disintegration. -/
theorem integral_numerator_eq
    [MeasurableSpace X] (μ : Measure X)
    (w : Fin n → ℝ) (r : Fin n → X → ℝ) (f : Fin n → X → ℝ)
    (hd : ∀ x, density w r x ≠ 0) :
    (∫ x, numerator w r f x ∂μ) =
      ∫ x, density w r x * posterior w r f x ∂μ := by
  apply integral_congr_ae
  filter_upwards [] with x
  exact (reconstruct_numerator w r f x (hd x)).symm

end AngleMix

#print axioms AngleMix.integral_jointPosteriorProduct_eq

end
end Landau.Sharp
