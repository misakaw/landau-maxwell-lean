module
public import Sharp.Veil29MixturePathDerivative
public import Sharp.Veil29PosteriorAlgebra
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- The root-score derivative is the current density square root times the
posterior-centered component derivative. -/
theorem scaleMixture_root_score_deriv_simplified
    {n : ℕ} (weight σ τ : Fin n → ℝ) (q : ℝ) (x : Space 1)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ i, 0 < σ i) (hτ : ∀ i, 0 < τ i) :
    HasDerivAt
      (fun u => Real.sqrt (scaleMixtureDensity weight σ τ u x) *
        (scaleMixtureScore weight σ τ u x - scaleMixtureScore weight σ τ 1 x))
      (Real.sqrt (scaleMixtureDensity weight σ τ q x) *
        (AngleMix.posterior weight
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
            (scaleMixtureScore weight σ τ q x +
              scaleMixtureScore weight σ τ 1 x) / 2)) q := by
  have hmain := scaleMixture_root_score_hasDerivAt weight σ τ q x hw hsum
    hq0 hq1 hσ hτ
  have hden : 0 < scaleMixtureDensity weight σ τ q x :=
    scaleMixtureDensity_pos weight σ τ q x hw hsum hq0 hq1 hσ hτ
  let R : Fin n → Space 1 → ℝ := fun i X =>
    gauss (d := 1) (scalePath σ τ q i ^ 2) X
  let T : Fin n → Space 1 → ℝ := fun i X =>
    (τ i - σ i) / scalePath σ τ q i * ((X 0 / scalePath σ τ q i)^2 - 1)
  let F : Fin n → Space 1 → ℝ := fun i X => -(X 0) / scalePath σ τ q i ^ 2
  have hrec : scaleMixtureDensity weight σ τ q x *
      AngleMix.posterior weight R T x = AngleMix.numerator weight R T x := by
    exact AngleMix.reconstruct_numerator weight R T x (by
      simpa [R, scaleMixtureDensity] using hden.ne')
  have hroot : Real.sqrt (scaleMixtureDensity weight σ τ q x) ≠ 0 :=
    (Real.sqrt_ne_zero').2 hden
  have hnum : AngleMix.numerator weight R T x /
      (2 * Real.sqrt (scaleMixtureDensity weight σ τ q x)) =
      Real.sqrt (scaleMixtureDensity weight σ τ q x) *
        AngleMix.posterior weight R T x / 2 := by
    rw [← hrec]
    field_simp [hroot]
    rw [Real.sq_sqrt hden.le]
    ring
  have hscore : scaleMixtureScore weight σ τ q x =
      AngleMix.posterior weight R F x := by
    rfl
  have hderivEq :
      (AngleMix.numerator weight
          (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
          (fun i X => (τ i - σ i) / scalePath σ τ q i *
            ((X 0 / scalePath σ τ q i)^2 - 1)) x /
        (2 * Real.sqrt (scaleMixtureDensity weight σ τ q x))) *
          (scaleMixtureScore weight σ τ q x -
            scaleMixtureScore weight σ τ 1 x) +
        Real.sqrt (scaleMixtureDensity weight σ τ q x) *
          (AngleMix.posterior weight
              (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
              (fun i X => 2 * X 0 * (τ i - σ i) /
                (scalePath σ τ q i)^3) x +
            AngleMix.posterior weight
              (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
              (fun i X => (τ i - σ i) / scalePath σ τ q i *
                ((X 0 / scalePath σ τ q i)^2 - 1) *
                (-(X 0) / scalePath σ τ q i ^ 2)) x -
            AngleMix.posterior weight
              (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
              (fun i X => (τ i - σ i) / scalePath σ τ q i *
                ((X 0 / scalePath σ τ q i)^2 - 1)) x *
              scaleMixtureScore weight σ τ q x) =
      Real.sqrt (scaleMixtureDensity weight σ τ q x) *
        (AngleMix.posterior weight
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
            (scaleMixtureScore weight σ τ q x +
              scaleMixtureScore weight σ τ 1 x) / 2) := by
    rw [hnum, hscore]
    ring
  exact hmain.congr_deriv hderivEq

end Veil29
end
end Landau.Sharp
