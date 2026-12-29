module
public import Sharp.Veil29MixtureDerivativeSimplify
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Re-express the posterior derivative as the finite posterior average of
centered component contributions. -/
theorem scaleMixture_posterior_centered_sum
    {n : ℕ} (weight σ τ : Fin n → ℝ) (q : ℝ) (x : Space 1) :
    AngleMix.posterior weight
        (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
        (fun i X => 2 * X 0 * (τ i - σ i) / (scalePath σ τ q i)^3) x +
      AngleMix.posterior weight
        (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
        (fun i X => (τ i - σ i) / scalePath σ τ q i *
          ((X 0 / scalePath σ τ q i)^2 - 1) *
          (-(X 0) / scalePath σ τ q i ^ 2)) x -
      AngleMix.posterior weight
        (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
        (fun i X => (τ i - σ i) / scalePath σ τ q i *
          ((X 0 / scalePath σ τ q i)^2 - 1)) x *
      (scaleMixtureScore weight σ τ q x + scaleMixtureScore weight σ τ 1 x) / 2 =
    ∑ i, AngleMix.posteriorWeight weight
        (fun j X => gauss (d := 1) (scalePath σ τ q j ^ 2) X) i x *
      ((2 * (x 0) * (τ i - σ i) / (scalePath σ τ q i)^3) +
        ((τ i - σ i) / scalePath σ τ q i *
          ((x 0 / scalePath σ τ q i)^2 - 1) *
          (-(x 0) / scalePath σ τ q i ^ 2)) -
        ((τ i - σ i) / scalePath σ τ q i *
          ((x 0 / scalePath σ τ q i)^2 - 1) *
          (scaleMixtureScore weight σ τ q x +
            scaleMixtureScore weight σ τ 1 x) / 2)) := by
  let R : Fin n → Space 1 → ℝ := fun i X =>
    gauss (d := 1) (scalePath σ τ q i ^ 2) X
  let p : Fin n → ℝ := fun i => AngleMix.posteriorWeight weight R i x
  let T : Fin n → Space 1 → ℝ := fun i X =>
    (τ i - σ i) / scalePath σ τ q i * ((X 0 / scalePath σ τ q i)^2 - 1)
  let F : Fin n → Space 1 → ℝ := fun i X => -(X 0) / scalePath σ τ q i ^ 2
  let Fdot : Fin n → Space 1 → ℝ := fun i X =>
    2 * X 0 * (τ i - σ i) / (scalePath σ τ q i)^3
  have hscore : scaleMixtureScore weight σ τ q x =
      AngleMix.posterior weight R F x := by
    rfl
  have hF := AngleMix.posterior_eq_sum_weights weight R F x
  have hFdot := AngleMix.posterior_eq_sum_weights weight R Fdot x
  have hT := AngleMix.posterior_eq_sum_weights weight R T x
  have hTF := AngleMix.posterior_eq_sum_weights weight R (fun i X => T i X * F i X) x
  have hcenter := posterior_root_component_sum p (fun i => F i x)
    (fun i => Fdot i x) (fun i => T i x)
    (scaleMixtureScore weight σ τ 1 x)
  rw [← hFdot, ← hTF, ← hT, ← hF] at hcenter
  rw [hscore]
  calc
    _ = ∑ i, p i * (Fdot i x + T i x *
        (F i x - (AngleMix.posterior weight R F x +
          scaleMixtureScore weight σ τ 1 x) / 2)) := hcenter
    _ = ∑ i, AngleMix.posteriorWeight weight
        (fun j X => gauss (d := 1) (scalePath σ τ q j ^ 2) X) i x *
      ((2 * (x 0) * (τ i - σ i) / (scalePath σ τ q i)^3) +
        ((τ i - σ i) / scalePath σ τ q i *
          ((x 0 / scalePath σ τ q i)^2 - 1) *
          (-(x 0) / scalePath σ τ q i ^ 2)) -
        ((τ i - σ i) / scalePath σ τ q i *
          ((x 0 / scalePath σ τ q i)^2 - 1) *
          (AngleMix.posterior weight R F x +
            scaleMixtureScore weight σ τ 1 x) / 2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [p, R, T, F, Fdot]
      ring

/-- The mixture score is the negative observation coordinate times the
posterior mean precision. -/
theorem scaleMixture_score_precision
    {n : ℕ} (weight σ τ : Fin n → ℝ) (q : ℝ) (x : Space 1) :
    scaleMixtureScore weight σ τ q x =
      -(x 0) * (∑ i, AngleMix.posteriorWeight weight
        (fun j X => gauss (d := 1) (scalePath σ τ q j ^ 2) X) i x /
        (scalePath σ τ q i)^2) := by
  rw [scaleMixtureScore, AngleMix.posterior_eq_sum_weights]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end Veil29
end
end Landau.Sharp
