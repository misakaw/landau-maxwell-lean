module
public import Sharp.ScalarRisk29Noise
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ScalarRisk

def scalarGaussian : Measure ℝ := gaussianReal (0:ℝ) (2:ℝ).toNNReal

instance scalarGaussian_probability : IsProbabilityMeasure scalarGaussian := by
  dsimp [scalarGaussian]
  infer_instance

theorem scalarGaussian_second_moment :
    ∫ z : ℝ, z^2 ∂scalarGaussian = 2 := by
  have hv : Var[id; scalarGaussian] = 2 := by
    rw [show scalarGaussian = gaussianReal (0:ℝ) (2:ℝ).toNNReal by rfl,
      variance_id_gaussianReal]
    norm_num
  rw [variance_eq_integral (X := id) (μ := scalarGaussian)
    measurable_id'.aemeasurable] at hv
  simpa [scalarGaussian, integral_id_gaussianReal] using hv

theorem scalarGaussian_square_variance :
    Var[fun z : ℝ => z^2; scalarGaussian] = 8 := by
  have hmean : ∫ z : ℝ, z^2 ∂scalarGaussian = 2 := scalarGaussian_second_moment
  have hfour : ∫ z : ℝ, z^4 ∂scalarGaussian = 12 := by
    simpa [scalarGaussian] using gaussianReal_fourth_moment
  have hi2 : Integrable (fun z : ℝ => z^2) scalarGaussian := by
    have h := integrable_pow_of_mem_interior_integrableExpSet
      (X := id) (μ := scalarGaussian) (by simp [scalarGaussian]) 2
    simpa [id_eq] using h
  have hi4 : Integrable (fun z : ℝ => z^4) scalarGaussian := by
    have h := integrable_pow_of_mem_interior_integrableExpSet
      (X := id) (μ := scalarGaussian) (by simp [scalarGaussian]) 4
    simpa [id_eq] using h
  have hvar := variance_eq_integral (X := fun z : ℝ => z^2) (μ := scalarGaussian)
    (show AEMeasurable (fun z : ℝ => z^2) scalarGaussian by fun_prop)
  have hsplit :
      (∫ z : ℝ, (z^2 - 2)^2 ∂scalarGaussian) =
        (∫ z : ℝ, z^4 ∂scalarGaussian) - 4 * (∫ z : ℝ, z^2 ∂scalarGaussian) + 4 := by
    calc
      _ = ∫ z : ℝ, (fun y : ℝ => y^4 - 4 * y^2) z + (fun _ : ℝ => 4) z
          ∂scalarGaussian := by
        congr 1
        ext z
        ring_nf
      _ = (∫ z : ℝ, z^4 ∂scalarGaussian) - 4 * (∫ z : ℝ, z^2 ∂scalarGaussian) + 4 := by
        calc
          _ = (∫ z : ℝ, z^4 - 4*z^2 ∂scalarGaussian) +
              (∫ z : ℝ, (4:ℝ) ∂scalarGaussian) := by
            simpa using integral_add (hi4.sub (hi2.const_mul 4)) (integrable_const 4)
          _ = _ := by
            rw [integral_sub hi4 (hi2.const_mul 4), integral_const_mul]
            simp
  rw [hvar, hmean, hsplit, hfour, hmean]
  norm_num

theorem noise_radius_variance (q : ℕ) :
    Var[fun w : Space q => r2 w; noiseMeasure q] = 8 * (q:ℝ) := by
  classical
  have hmem : ∀ i : Fin q, MemLp (fun z : ℝ => z^2) 2 scalarGaussian := by
    intro i
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    have h := integrable_pow_of_mem_interior_integrableExpSet
      (X := id) (μ := scalarGaussian) (by simp [scalarGaussian]) 4
    convert h using 1
    ext z
    simp [id_eq]
    ring
  have hsum := variance_sum_pi (μ := fun _ : Fin q =>
    gaussianReal (0:ℝ) (2:ℝ).toNNReal)
    (X := fun _ z => z^2) hmem
  calc
    Var[fun w : Space q => r2 w; noiseMeasure q] =
        Var[∑ i : Fin q, fun w : Space q => (w i)^2;
          Measure.pi (fun _ : Fin q => gaussianReal (0:ℝ) (2:ℝ).toNNReal)] := by
      congr 1
      ext w
      simp [r2]
    _ = ∑ i : Fin q, Var[fun z : ℝ => z^2; scalarGaussian] := hsum
    _ = 8 * (q:ℝ) := by
      calc
        _ = ∑ _i : Fin q, (8:ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact scalarGaussian_square_variance
        _ = 8 * (q:ℝ) := by simp; ring

end ScalarRisk
end
end Landau.Sharp
