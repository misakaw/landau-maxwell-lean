module
public import Sharp.Veil29MixtureCenteredSum
public import Sharp.Veil29MixtureDensityBound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- The derivative of the root-density score discrepancy is controlled
pointwise by a labelled Gaussian envelope. -/
theorem scaleMixture_root_score_deriv_sq_le
    {n : ℕ} (weight σ τ : Fin n → ℝ) (q : ℝ) (x : Space 1) (c : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (hσ : ∀ i, Real.sqrt c ≤ σ i) (hτ : ∀ i, Real.sqrt c ≤ τ i) :
    (deriv (fun u => Real.sqrt (scaleMixtureDensity weight σ τ u x) *
      (scaleMixtureScore weight σ τ u x - scaleMixtureScore weight σ τ 1 x)) q)^2 ≤
      ∑ i, weight i * gauss (d := 1) (scalePath σ τ q i ^ 2) x *
        ((τ i - σ i)^2 / c^2 *
          ((x 0 / scalePath σ τ q i)^2 *
            envelope ((x 0 / scalePath σ τ q i)^2))) := by
  have hd := scaleMixture_root_score_deriv_simplified weight σ τ q x hw hsum
    hq0 hq1
    (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hσ i))
    (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i))
  have hcenter := scaleMixture_posterior_centered_sum weight σ τ q x
  have hbound := scaleMixture_density_coefficient_sq_le weight σ τ q x c
    hw hsum hq0 hq1 hc hσ hτ
  have hden := scaleMixtureDensity_pos weight σ τ q x hw hsum hq0 hq1
    (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hσ i))
    (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i))
  have hderiv : HasDerivAt
      (fun u => Real.sqrt (scaleMixtureDensity weight σ τ u x) *
        (scaleMixtureScore weight σ τ u x - scaleMixtureScore weight σ τ 1 x))
      (Real.sqrt (scaleMixtureDensity weight σ τ q x) *
        ∑ i, AngleMix.posteriorWeight weight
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
                    (τ j)^2))))) q := by
    refine hd.congr_deriv ?_
    rw [scaleMixture_posterior_centered_sum weight σ τ q x,
      scaleMixture_score_precision weight σ τ q x,
      scaleMixture_score_precision weight σ τ 1 x]
    have hprec1 : (∑ j, AngleMix.posteriorWeight weight
        (fun k X => gauss (d := 1) (scalePath σ τ 1 k ^ 2) X) j x /
        (scalePath σ τ 1 j)^2) =
        ∑ j, AngleMix.posteriorWeight weight
          (fun k X => gauss (d := 1) (scalePath σ τ 1 k ^ 2) X) j x /
          (τ j)^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [scalePath]
    rw [hprec1]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hderiv.deriv]
  rw [mul_pow, Real.sq_sqrt hden.le]
  exact hbound

end Veil29
end
end Landau.Sharp
