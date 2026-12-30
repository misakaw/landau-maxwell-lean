module
public import Sharp.Aperture29Frame
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Aperture
open Flex (Mat)
variable {q : ℕ} {k : Fin (q+1)}

/-- The two normalized terminal identities imply every scalar identity
needed by the block form of the precision. -/
theorem precision_scalars_of_core (f : Sill.Frame) (T δ ξ u v : ℝ)
    (hL : Keel.low (q+1) T δ ξ ≠ 0)
    (hH : Keel.high (q+1) T δ ξ ≠ 0) (_hu : u ≠ 0)
    (hsH : LimitCost.scales k T δ ξ k = u)
    (hsC : ∀ i, LimitCost.scales k T δ ξ (k.succAbove i) = v)
    (hv : v^2 = Keel.high (q+1) T δ ξ)
    (hm : f.m*u^2 = Keel.low (q+1) T δ ξ)
    (hB : f.B*u^2 = f.S*Keel.high (q+1) T δ ξ)
    (hb : f.b = 1) :
    (LimitCost.intercept k T δ ξ k k - LimitCost.slope k T δ ξ k k*f.m = 1/f.m) ∧
    (LimitCost.slope k T δ ξ k k*f.B*f.N = f.S*f.N/f.m) ∧
    (∀ i, LimitCost.intercept k T δ ξ k (k.succAbove i) = 0) ∧
    (∀ i, LimitCost.slope k T δ ξ k (k.succAbove i)*f.N = f.N/f.m) ∧
    (∀ i, LimitCost.intercept k T δ ξ (k.succAbove i) k = 0) ∧
    (∀ i, LimitCost.slope k T δ ξ (k.succAbove i) k*f.N = f.N/f.m) ∧
    (∀ i j, LimitCost.intercept k T δ ξ (k.succAbove i) (k.succAbove j) -
      LimitCost.slope k T δ ξ (k.succAbove i) (k.succAbove j)*f.b*Sill.diag i j =
        Sill.diag i j) ∧
    (∀ i j, LimitCost.slope k T δ ξ (k.succAbove i) (k.succAbove j)*f.S*f.N =
      f.N*f.B/f.m) := by
  have hm0 : f.m ≠ 0 := by
    intro hz
    rw [hz] at hm
    have : Keel.low (q+1) T δ ξ = 0 := by simpa using hm.symm
    exact hL this
  have hU2 : u^2 = Keel.low (q+1) T δ ξ/f.m := by
    field_simp [hm0]
    nlinarith [hm]
  have hU : u*u = Keel.low (q+1) T δ ξ/f.m := by nlinarith [hU2]
  have hVmul : v*v = Keel.high (q+1) T δ ξ := by nlinarith [hv]
  have hUV : (u*v)^2 = Keel.low (q+1) T δ ξ / f.m * Keel.high (q+1) T δ ξ := by
    rw [mul_pow, hU2, hv]
  have hVU : (v*u)^2 = Keel.high (q+1) T δ ξ *
      (Keel.low (q+1) T δ ξ / f.m) := by rw [mul_pow, hv, hU2]
  have hVV : (v*v)^2 = (Keel.high (q+1) T δ ξ)^2 := by rw [mul_pow, hv]; ring
  have hGap : LimitCost.gap (q+1) T δ ξ =
      (Keel.low (q+1) T δ ξ*Keel.high (q+1) T δ ξ)⁻¹ := rfl
  constructor
  · rw [LimitCost.intercept, LimitCost.slope, hsH, hGap, hU]
    rw [show (1 : Mat (q+1)) k k = 1 by simp]
    field_simp [hL, hH, hm0]
    ring
  constructor
  · rw [LimitCost.slope, hsH, hGap]
    calc
      (Keel.low (q+1) T δ ξ * Keel.high (q+1) T δ ξ)⁻¹ * (u*u)^2 * f.B * f.N =
          (Keel.low (q+1) T δ ξ * Keel.high (q+1) T δ ξ)⁻¹ * u^2 *
            (f.B*u^2) * f.N := by ring
      _ = (Keel.low (q+1) T δ ξ * Keel.high (q+1) T δ ξ)⁻¹ * u^2 *
            (f.S*Keel.high (q+1) T δ ξ) * f.N := by rw [hB]
      _ = f.S*f.N/f.m := by
        rw [hU2]
        field_simp [hL, hH, hm0]
  constructor
  · intro i
    simp [LimitCost.intercept, LimitCost.scales]
  constructor
  · intro i
    rw [LimitCost.slope, hsH, hsC i, hGap, hUV]
    field_simp [hL, hH, hm0]
  constructor
  · intro i
    simp [LimitCost.intercept, LimitCost.scales]
  constructor
  · intro i
    rw [LimitCost.slope, hsC i, hsH, hGap, hVU]
    field_simp [hL, hH, hm0]
  constructor
  · intro i j
    by_cases hij : i = j
    · subst j
      rw [LimitCost.intercept, LimitCost.slope, hGap, hb]
      simp_rw [hsC i]
      rw [hVV]
      rw [hVmul]
      simp only [Matrix.one_apply, ite_true]
      simp only [Sill.diag, ite_true]
      field_simp [hL, hH]
      ring
    · simp [LimitCost.intercept, LimitCost.slope, LimitCost.scales, Sill.diag, hij]
  · intro i j
    rw [LimitCost.slope, hGap]
    simp_rw [hsC i, hsC j]
    rw [hVV]
    calc
      (Keel.low (q+1) T δ ξ * Keel.high (q+1) T δ ξ)⁻¹ *
          Keel.high (q+1) T δ ξ ^ 2 * f.S * f.N =
          (Keel.low (q+1) T δ ξ * Keel.high (q+1) T δ ξ)⁻¹ *
            Keel.high (q+1) T δ ξ * (f.S*Keel.high (q+1) T δ ξ) * f.N := by ring
      _ = (Keel.low (q+1) T δ ξ * Keel.high (q+1) T δ ξ)⁻¹ *
            Keel.high (q+1) T δ ξ * (f.B*u^2) * f.N := by rw [← hB]
      _ = f.N*f.B/f.m := by
        rw [hU2]
        field_simp [hL, hH, hm0]

end Aperture
end
end Landau.Sharp
