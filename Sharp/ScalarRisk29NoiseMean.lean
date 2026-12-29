module
public import Sharp.ScalarRisk29RadialNoise
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ScalarRisk

private theorem scalarGaussian_first_moment :
    ∫ z : ℝ, z ∂scalarGaussian = 0 := by
  simp [scalarGaussian, integral_id_gaussianReal]

theorem noise_linear_mean {q : ℕ} (a : Space q) :
    ∫ w : Space q, a ⬝ᵥ w ∂noiseMeasure q = 0 := by
  classical
  let ν : Measure ℝ := scalarGaussian
  have hmem : ∀ i : Fin q, MemLp (fun z : ℝ => a i * z) 2 ν := by
    intro i
    have h := memLp_id_gaussianReal (μ := (0:ℝ)) (v := (2:ℝ).toNNReal)
      ((2:ℝ).toNNReal)
    simpa [ν, scalarGaussian, id_eq] using h.const_mul (a i)
  have hterm : ∀ i : Fin q, Integrable (fun w : Space q => a i * w i) (noiseMeasure q) := by
    intro i
    have hi : Integrable (fun z : ℝ => a i * z) ν := (hmem i).integrable (by norm_num)
    exact integrable_comp_eval hi
  calc
    _ = ∫ w : Space q, ∑ i : Fin q, a i * w i ∂noiseMeasure q := by
      apply integral_congr_ae
      filter_upwards with w
      simp [dotProduct]
    _ = ∑ i : Fin q, ∫ w : Space q, a i * w i ∂noiseMeasure q :=
      integral_finsetSum _ (fun i _ => hterm i)
    _ = ∑ i : Fin q, a i * ∫ z : ℝ, z ∂ν := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := integral_comp_eval (μ := fun _ : Fin q => scalarGaussian)
        (i := i) (f := fun z : ℝ => a i * z)
        ((hmem i).integrable (by norm_num)).aestronglyMeasurable
      calc
        (∫ w : Space q, a i * w i ∂noiseMeasure q) = ∫ z : ℝ, a i * z ∂ν := by
          simpa [noiseMeasure, ν, scalarGaussian] using h
        _ = a i * ∫ z : ℝ, z ∂ν := by rw [integral_const_mul]
    _ = 0 := by
      simp [ν, scalarGaussian_first_moment]

theorem noise_linear_second_moment {q : ℕ} (a : Space q) :
    ∫ w : Space q, (a ⬝ᵥ w)^2 ∂noiseMeasure q = 2 * r2 a := by
  rw [← variance_of_integral_eq_zero (by fun_prop) (noise_linear_mean a)]
  exact noise_linear_variance a

end ScalarRisk
end
end Landau.Sharp
