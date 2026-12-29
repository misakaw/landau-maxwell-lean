module
public import Sharp.Veil29FiniteJensen
@[expose] public section
namespace Landau.Sharp
open Finset
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Weighted Jensen estimate with a different signed scale displacement at
each latent label. -/
theorem finite_weighted_scaled_bracket_sq_le
    {ι : Type*} [Fintype ι] (p n a delta : ι → ℝ) (b : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpSum : ∑ i, p i = 1)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (∑ i, p i * (delta i * n i *
      (a i * (3 - n i ^ 2) + b * (n i ^ 2 - 1)))) ^ 2 ≤
      ∑ i, p i * (delta i ^ 2 * n i ^ 2 * envelope (n i ^ 2)) := by
  let q : ι → ℝ := fun i =>
    delta i * n i * (a i * (3 - n i ^ 2) + b * (n i ^ 2 - 1))
  let pr : ι → ℝ := fun i => Real.sqrt (p i)
  let qr : ι → ℝ := fun i => Real.sqrt (p i) * q i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ pr qr
  have hleft : (∑ i, pr i * qr i) = ∑ i, p i * q i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [pr, qr]
    calc
      Real.sqrt (p i) * (Real.sqrt (p i) * q i) =
          (Real.sqrt (p i))^2 * q i := by ring
      _ = p i * q i := by rw [Real.sq_sqrt (hp i)]
  have hpr : (∑ i, pr i ^ 2) = 1 := by
    calc
      _ = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [pr]
        exact Real.sq_sqrt (hp i)
      _ = 1 := hpSum
  have hqr : (∑ i, qr i ^ 2) = ∑ i, p i * q i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [qr]
    rw [mul_pow, Real.sq_sqrt (hp i)]
  have hbase : (∑ i, p i * q i)^2 ≤ ∑ i, p i * q i^2 := by
    rw [hleft, hpr, one_mul, hqr] at hcs
    exact hcs
  have hterm (i : ι) : q i ^ 2 ≤
      delta i ^ 2 * n i ^ 2 * envelope (n i ^ 2) := by
    dsimp [q]
    have h := scale_score_bracket_sq_le (n i ^ 2) (a i) b (sq_nonneg _) (ha0 i)
      (ha1 i) hb0 hb1
    have hm := mul_nonneg (sq_nonneg (delta i * n i)) (sub_nonneg.mpr h)
    nlinarith [hm]
  have hsum : ∑ i, p i * q i ^ 2 ≤
      ∑ i, p i * (delta i ^ 2 * n i ^ 2 * envelope (n i ^ 2)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (hterm i) (hp i)
  dsimp [q] at hbase ⊢
  exact hbase.trans hsum

end Veil29
end
end Landau.Sharp
