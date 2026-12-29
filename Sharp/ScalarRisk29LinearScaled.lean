module
public import Sharp.ScalarRisk29LinearMemLp
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ScalarRisk

private theorem dotProduct_smul_right {q : ℕ} (a w : Space q) (c : ℝ) :
    a ⬝ᵥ (c • w) = c * (a ⬝ᵥ w) := by
  rw [dotProduct, dotProduct]
  calc
    (∑ i : Fin q, a i * (c * w i)) = ∑ i : Fin q, c * (a i * w i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = c * ∑ i : Fin q, a i * w i := by rw [Finset.mul_sum]

theorem scaled_noise_linear_memLp {q : ℕ} {S : ℝ} (_hS : 0 < S) (a : Space q) :
    MemLp (fun w : Space q => a ⬝ᵥ (Real.sqrt (S/2) • w)) 2 (noiseMeasure q) := by
  have h := (noise_linear_memLp a).const_mul (Real.sqrt (S/2))
  convert h using 1
  ext w
  rw [dotProduct_smul_right]

theorem scaled_noise_linear_mean {q : ℕ} {S : ℝ} (_hS : 0 < S) (a : Space q) :
    ∫ w : Space q, a ⬝ᵥ (Real.sqrt (S/2) • w) ∂noiseMeasure q = 0 := by
  calc
    _ = Real.sqrt (S/2) * ∫ w : Space q, a ⬝ᵥ w ∂noiseMeasure q := by
      calc
        _ = ∫ w : Space q, Real.sqrt (S/2) * (a ⬝ᵥ w) ∂noiseMeasure q := by
          apply integral_congr_ae
          filter_upwards with w
          rw [dotProduct_smul_right]
        _ = _ := integral_const_mul _ _
    _ = 0 := by rw [noise_linear_mean]; ring

theorem scaled_noise_linear_second_moment {q : ℕ} {S : ℝ} (hS : 0 < S) (a : Space q) :
    ∫ w : Space q, (a ⬝ᵥ (Real.sqrt (S/2) • w))^2 ∂noiseMeasure q = S * r2 a := by
  have hscale : (Real.sqrt (S/2))^2 = S/2 := by
    rw [Real.sq_sqrt (by positivity)]
  calc
    _ = (Real.sqrt (S/2))^2 * ∫ w : Space q, (a ⬝ᵥ w)^2 ∂noiseMeasure q := by
      calc
        _ = ∫ w : Space q, (Real.sqrt (S/2))^2 * (a ⬝ᵥ w)^2 ∂noiseMeasure q := by
          apply integral_congr_ae
          filter_upwards with w
          rw [dotProduct_smul_right]
          ring
        _ = _ := integral_const_mul _ _
    _ = (Real.sqrt (S/2))^2 * (2 * r2 a) := by rw [noise_linear_second_moment]
    _ = S * r2 a := by rw [hscale]; ring

end ScalarRisk
end
end Landau.Sharp
