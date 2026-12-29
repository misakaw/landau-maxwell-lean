module
public import Sharp.ScalarRisk29LinearScaled
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ScalarRisk

theorem linear_error_decomposition {q : ℕ} (ρ R : ℝ) (u ξ η : Space q)
    (hu : r2 u = R) :
    u ⬝ᵥ (u + η) - (ρ * (ξ ⬝ᵥ (u + η)) + R * (1-ρ^2)) =
      ρ * (ρ*R - ξ ⬝ᵥ u) + (u - ρ • ξ) ⬝ᵥ η := by
  have huu : u ⬝ᵥ u = R := by simpa [r2, dotProduct, pow_two] using hu
  rw [dotProduct_add, dotProduct_add, sub_dotProduct, smul_dotProduct, huu]
  ring

theorem linear_error_risk {q : ℕ} {S ρ R : ℝ} (hS : 0 < S)
    (u ξ : Space q) (hu : r2 u = R) :
    ∫ w : Space q,
      (u ⬝ᵥ (u + Real.sqrt (S/2) • w) -
        (ρ * (ξ ⬝ᵥ (u + Real.sqrt (S/2) • w)) + R * (1-ρ^2)))^2
      ∂noiseMeasure q =
        ρ^2 * (ρ*R - ξ ⬝ᵥ u)^2 + S * r2 (u - ρ • ξ) := by
  let C : ℝ := ρ * (ρ*R - ξ ⬝ᵥ u)
  let a : Space q := u - ρ • ξ
  let z : Space q → ℝ := fun w => a ⬝ᵥ (Real.sqrt (S/2) • w)
  have hmem := scaled_noise_linear_memLp hS a
  have hz : Integrable z (noiseMeasure q) := by
    exact hmem.integrable (by norm_num)
  have hz2 : Integrable (fun w => z w^2) (noiseMeasure q) := hmem.integrable_sq
  have hm : ∫ w, z w ∂noiseMeasure q = 0 := scaled_noise_linear_mean hS a
  have hv : ∫ w, z w^2 ∂noiseMeasure q = S * r2 a :=
    scaled_noise_linear_second_moment hS a
  have hsquare :
      (∫ w : Space q, (C + z w)^2 ∂noiseMeasure q) = C^2 + S * r2 a := by
    calc
      _ = ∫ w : Space q, C^2 + (2*C*z w + z w^2) ∂noiseMeasure q := by
        apply integral_congr_ae
        filter_upwards with w
        ring
      _ = (∫ _ : Space q, C^2 ∂noiseMeasure q) +
          ∫ w : Space q, 2*C*z w + z w^2 ∂noiseMeasure q := by
        simpa using integral_add (integrable_const _) ((hz.const_mul (2*C)).add hz2)
      _ = C^2 + ((2*C) * ∫ w : Space q, z w ∂noiseMeasure q +
          ∫ w : Space q, z w^2 ∂noiseMeasure q) := by
        rw [integral_const, integral_add (hz.const_mul (2*C)) hz2, integral_const_mul]
        simp
      _ = C^2 + S * r2 a := by rw [hm, hv]; ring
  calc
    _ = ∫ w : Space q, (C + z w)^2 ∂noiseMeasure q := by
      apply integral_congr_ae
      filter_upwards with w
      rw [linear_error_decomposition ρ R u ξ (Real.sqrt (S/2) • w) hu]
    _ = C^2 + S * r2 a := hsquare
    _ = ρ^2 * (ρ*R - ξ ⬝ᵥ u)^2 + S * r2 (u - ρ • ξ) := by
      dsimp [C, a]
      ring

end ScalarRisk
end
end Landau.Sharp
