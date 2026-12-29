module
public import Sharp.Veil29MixturePosteriorBound
@[expose] public section
namespace Landau.Sharp
open Finset Landau.Velocity
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- After multiplying by the mixture density, the posterior derivative bound
becomes a direct bound by the labelled Gaussian densities. -/
theorem scaleMixture_density_coefficient_sq_le
    {n : ℕ} (weight σ τ : Fin n → ℝ) (q : ℝ) (x : Space 1) (c : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (hσ : ∀ i, Real.sqrt c ≤ σ i) (hτ : ∀ i, Real.sqrt c ≤ τ i) :
    scaleMixtureDensity weight σ τ q x *
      (∑ i, AngleMix.posteriorWeight weight
        (fun j X => gauss (d := 1) (scalePath σ τ q j ^ 2) X) i x *
        (2 * (x 0) * (τ i - σ i) / (scalePath σ τ q i)^3 +
          (τ i - σ i) / scalePath σ τ q i *
            ((x 0 / scalePath σ τ q i)^2 - 1) *
            (-(x 0) / (scalePath σ τ q i)^2 + (x 0) / 2 *
              ((∑ j, AngleMix.posteriorWeight weight
                  (fun k X => gauss (d := 1) (scalePath σ τ q k ^ 2) X) j x /
                  (scalePath σ τ q j)^2) +
               (∑ j, AngleMix.posteriorWeight weight
                  (fun k X => gauss (d := 1) (scalePath σ τ 1 k ^ 2) X) j x /
                  (τ j)^2))))) ^ 2 ≤
      ∑ i, weight i * gauss (d := 1) (scalePath σ τ q i ^ 2) x *
        ((τ i - σ i)^2 / c^2 *
          ((x 0 / scalePath σ τ q i)^2 *
            envelope ((x 0 / scalePath σ τ q i)^2))) := by
  have hden := scaleMixtureDensity_pos weight σ τ q x hw hsum hq0 hq1
    (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hσ i))
    (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i))
  have hcoeff := scaleMixture_path_coefficient_sq_le weight σ τ q x c
    hw hsum hq0 hq1 hc hσ hτ
  have hmul := mul_le_mul_of_nonneg_left hcoeff hden.le
  have hDne : (∑ i, weight i * gauss (d := 1)
      (scalePath σ τ q i ^ 2) x) ≠ 0 := by
    simpa [scaleMixtureDensity, AngleMix.density] using hden.ne'
  have hposteriorDen : AngleMix.density weight
      (fun j X => gauss (d := 1) (scalePath σ τ q j ^ 2) X) x ≠ 0 := by
    simpa [scaleMixtureDensity] using hden.ne'
  have hsumEq : scaleMixtureDensity weight σ τ q x *
      (∑ i, AngleMix.posteriorWeight weight
        (fun j X => gauss (d := 1) (scalePath σ τ q j ^ 2) X) i x *
        ((τ i - σ i)^2 / c^2 *
          ((x 0 / scalePath σ τ q i)^2 *
            envelope ((x 0 / scalePath σ τ q i)^2)))) =
      ∑ i, weight i * gauss (d := 1) (scalePath σ τ q i ^ 2) x *
        ((τ i - σ i)^2 / c^2 *
          ((x 0 / scalePath σ τ q i)^2 *
            envelope ((x 0 / scalePath σ τ q i)^2))) := by
    unfold scaleMixtureDensity AngleMix.density AngleMix.posteriorWeight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [hposteriorDen]
    simp only [AngleMix.density]
    ring_nf
  calc
    scaleMixtureDensity weight σ τ q x *
        (∑ i, AngleMix.posteriorWeight weight
          (fun j X => gauss (d := 1) (scalePath σ τ q j ^ 2) X) i x *
          (2 * (x 0) * (τ i - σ i) / (scalePath σ τ q i)^3 +
            (τ i - σ i) / scalePath σ τ q i *
              ((x 0 / scalePath σ τ q i)^2 - 1) *
              (-(x 0) / (scalePath σ τ q i)^2 + (x 0) / 2 *
                ((∑ j, AngleMix.posteriorWeight weight
                    (fun k X => gauss (d := 1) (scalePath σ τ q k ^ 2) X) j x /
                    (scalePath σ τ q j)^2) +
                 (∑ j, AngleMix.posteriorWeight weight
                    (fun k X => gauss (d := 1) (scalePath σ τ 1 k ^ 2) X) j x /
                    (τ j)^2))))) ^ 2 ≤
        scaleMixtureDensity weight σ τ q x *
          (∑ i, AngleMix.posteriorWeight weight
            (fun j X => gauss (d := 1) (scalePath σ τ q j ^ 2) X) i x *
            ((τ i - σ i)^2 / c^2 *
              ((x 0 / scalePath σ τ q i)^2 *
                envelope ((x 0 / scalePath σ τ q i)^2)))) := hmul
    _ = _ := hsumEq

end Veil29
end
end Landau.Sharp
