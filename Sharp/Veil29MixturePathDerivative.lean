module
public import Sharp.Veil29MixtureDefinitions
public import Sharp.Veil29FinitePath
@[expose] public section
namespace Landau.Sharp
open Filter Landau.Velocity
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Derivative of the square-root density times the score difference along the
linear standard-deviation coupling of a finite one-dimensional scale mixture. -/
theorem scaleMixture_root_score_hasDerivAt
    {n : ℕ} (weight σ τ : Fin n → ℝ) (q : ℝ) (x : Space 1)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ i, 0 < σ i) (hτ : ∀ i, 0 < τ i) :
    HasDerivAt
      (fun u => Real.sqrt (scaleMixtureDensity weight σ τ u x) *
        (scaleMixtureScore weight σ τ u x -
          scaleMixtureScore weight σ τ 1 x))
      (((AngleMix.numerator weight
          (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
          (fun i X => ((τ i - σ i) / scalePath σ τ q i) *
              ((X 0 / scalePath σ τ q i)^2 - 1)) x) /
          (2 * Real.sqrt (scaleMixtureDensity weight σ τ q x))) *
          (scaleMixtureScore weight σ τ q x -
            scaleMixtureScore weight σ τ 1 x) +
        Real.sqrt (scaleMixtureDensity weight σ τ q x) *
          (AngleMix.posterior weight
              (fun i X => gauss (d := 1) (scalePath σ τ q i ^ 2) X)
              (fun i X => 2 * (X 0) * (τ i - σ i) /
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
              scaleMixtureScore weight σ τ q x)) q := by
  let R : ℝ → Fin n → Space 1 → ℝ := fun u i X =>
    gauss (d := 1) (scalePath σ τ u i ^ 2) X
  let F : ℝ → Fin n → Space 1 → ℝ := fun u i X =>
    -(X 0) / scalePath σ τ u i ^ 2
  let T : Fin n → Space 1 → ℝ := fun i X =>
    (τ i - σ i) / scalePath σ τ q i *
      ((X 0 / scalePath σ τ q i)^2 - 1)
  let Fdot : Fin n → Space 1 → ℝ := fun i X =>
    2 * (X 0) * (τ i - σ i) / (scalePath σ τ q i)^3
  have hden : 0 < AngleMix.density weight (R q) x := by
    simpa [R, scaleMixtureDensity] using
      scaleMixtureDensity_pos weight σ τ q x hw hsum hq0 hq1 hσ hτ
  have hR : ∀ i, HasDerivAt (fun u => R u i x) (R q i x * T i x) q := by
    intro i
    convert scalePath_gauss_hasDerivAt σ τ q i x hq0 hq1 (hσ i) (hτ i) using 1
    dsimp [R, T]
    ring
  have hF : ∀ i, HasDerivAt (fun u => F u i x) (Fdot i x) q := by
    intro i
    simpa [F, Fdot] using scalePath_score_hasDerivAt σ τ q i x hq0 hq1 (hσ i) (hτ i)
  have hmain := finite_root_score_path_hasDerivAt weight R F T Fdot
    (scaleMixtureScore weight σ τ 1 x) q x hden hR hF
  simpa [R, F, T, Fdot, scaleMixtureDensity, scaleMixtureScore] using hmain

end Veil29
end
end Landau.Sharp
