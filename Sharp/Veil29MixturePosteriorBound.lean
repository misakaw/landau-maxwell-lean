module
public import Sharp.Veil29MixturePathDerivative
public import Sharp.Veil29PosteriorDerivativeBound
@[expose] public section
namespace Landau.Sharp
open Finset Landau.Velocity
noncomputable section
set_option autoImplicit false

namespace Veil29

theorem scalePath_lower_bound {n : ℕ} (σ τ : Fin n → ℝ) (q c : ℝ)
    (i : Fin n) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : Real.sqrt c ≤ σ i) (hτ : Real.sqrt c ≤ τ i) :
    Real.sqrt c ≤ scalePath σ τ q i := by
  rw [scalePath, show σ i + q * (τ i - σ i) = (1-q)*σ i+q*τ i by ring]
  calc
    Real.sqrt c = (1-q) * Real.sqrt c + q * Real.sqrt c := by ring
    _ ≤ (1-q) * σ i + q * τ i := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hσ (by linarith))
        (mul_le_mul_of_nonneg_left hτ hq0)

/-- The pointwise derivative coefficient of the finite-mixture root-score
path obeys the scale-free Gaussian envelope estimate. -/
theorem scaleMixture_path_coefficient_sq_le
    {n : ℕ} (weight σ τ : Fin n → ℝ) (q : ℝ) (x : Space 1) (c : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (hσ : ∀ i, Real.sqrt c ≤ σ i) (hτ : ∀ i, Real.sqrt c ≤ τ i) :
    (∑ i, AngleMix.posteriorWeight weight
        (fun j X => gauss (d := 1) (scalePath σ τ q j ^ 2) X) i x *
      (2 * (x 0) * (τ i - σ i) / (scalePath σ τ q i)^3 +
        (τ i - σ i) / scalePath σ τ q i * ((x 0 / scalePath σ τ q i)^2 - 1) *
          (-(x 0) / (scalePath σ τ q i)^2 + (x 0) / 2 *
            ((∑ j, AngleMix.posteriorWeight weight
                (fun k X => gauss (d := 1) (scalePath σ τ q k ^ 2) X) j x /
                (scalePath σ τ q j)^2) +
             (∑ j, AngleMix.posteriorWeight weight
                (fun k X => gauss (d := 1) (scalePath σ τ 1 k ^ 2) X) j x /
                (τ j)^2))))) ^ 2 ≤
      ∑ i, AngleMix.posteriorWeight weight
          (fun j X => gauss (d := 1) (scalePath σ τ q j ^ 2) X) i x *
        ((τ i - σ i)^2 / c^2 *
          ((x 0 / scalePath σ τ q i)^2 *
            envelope ((x 0 / scalePath σ τ q i)^2))) := by
  let r : Fin n → Space 1 → ℝ := fun i X =>
    gauss (d := 1) (scalePath σ τ q i ^ 2) X
  let z : Fin n → Space 1 → ℝ := fun i X =>
    gauss (d := 1) (scalePath σ τ 1 i ^ 2) X
  let p : Fin n → ℝ := fun i => AngleMix.posteriorWeight weight r i x
  let qpost : Fin n → ℝ := fun i => AngleMix.posteriorWeight weight z i x
  have hden : 0 < AngleMix.density weight r x := by
    simpa [r, scaleMixtureDensity] using
      scaleMixtureDensity_pos weight σ τ q x hw hsum hq0 hq1
        (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hσ i))
        (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i))
  have hden1 : 0 < AngleMix.density weight z x := by
    have := scaleMixtureDensity_pos weight σ τ 1 x hw hsum
      (by norm_num) (by norm_num)
      (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hσ i))
      (fun i => lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i))
    simpa [z, scaleMixtureDensity] using this
  have hcur : ∀ i, Real.sqrt c ≤ scalePath σ τ q i := by
    intro i
    exact scalePath_lower_bound σ τ q c i hq0 hq1 (hσ i) (hτ i)
  have hcurPos : ∀ i, 0 < scalePath σ τ q i := by
    intro i
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hcur i)
  have hendPos : ∀ i, 0 < scalePath σ τ 1 i := by
    intro i
    simpa [scalePath] using (lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i))
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    dsimp [p, AngleMix.posteriorWeight, r, AngleMix.density]
    apply div_nonneg
    · exact mul_nonneg (hw i) (le_of_lt (gauss_pos x
        (sq_pos_of_pos (hcurPos i))))
    · exact hden.le
  have hq : ∀ i, 0 ≤ qpost i := by
    intro i
    dsimp [qpost, AngleMix.posteriorWeight, z, AngleMix.density]
    apply div_nonneg
    · exact mul_nonneg (hw i) (le_of_lt (gauss_pos x
        (sq_pos_of_pos (hendPos i))))
    · exact hden1.le
  have hpSum : ∑ i, p i = 1 := by
    dsimp [p]
    exact AngleMix.posteriorWeight_sum weight r x hden.ne'
  have hqSum : ∑ i, qpost i = 1 := by
    dsimp [qpost]
    exact AngleMix.posteriorWeight_sum weight z x hden1.ne'
  have hterm : ∀ i, Real.sqrt c ≤ τ i := hτ
  have hmain := finite_posterior_path_derivative_sq_le p qpost
    (fun i => scalePath σ τ q i) τ (fun i => τ i - σ i) (x 0) c hc hp hq hpSum hqSum
    hcur hterm
  simpa [p, qpost, r, z, AngleMix.posteriorWeight, AngleMix.density,
    scalePath] using hmain

end Veil29
end
end Landau.Sharp
