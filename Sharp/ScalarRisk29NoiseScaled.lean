module
public import Sharp.ScalarRisk29NoiseMean
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ScalarRisk

theorem noise_radius_mean (q : ℕ) :
    ∫ w : Space q, r2 w ∂noiseMeasure q = 2 * (q:ℝ) := by
  classical
  have hi : Integrable (fun z : ℝ => z^2) scalarGaussian := by
    exact integrable_pow_of_mem_interior_integrableExpSet
      (X := id) (μ := scalarGaussian) (by simp [scalarGaussian]) 2
  have hterm : ∀ i : Fin q, Integrable (fun w : Space q => (w i)^2) (noiseMeasure q) := by
    intro i
    exact integrable_comp_eval (μ := fun _ : Fin q => scalarGaussian) (i := i) hi
  calc
    _ = ∫ w : Space q, ∑ i : Fin q, (w i)^2 ∂noiseMeasure q := by
      apply integral_congr_ae
      filter_upwards with w
      simp [r2]
    _ = ∑ i : Fin q, ∫ w : Space q, (w i)^2 ∂noiseMeasure q :=
      integral_finsetSum _ (fun i _ => hterm i)
    _ = ∑ i : Fin q, ∫ z : ℝ, z^2 ∂scalarGaussian := by
      apply Finset.sum_congr rfl
      intro i hmem
      simpa [noiseMeasure, scalarGaussian] using
        (integral_comp_eval (μ := fun _ : Fin q => scalarGaussian) (i := i)
          (f := fun z : ℝ => z^2) hi.aestronglyMeasurable)
    _ = 2 * (q:ℝ) := by
      calc
        _ = ∑ _i : Fin q, (2:ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact scalarGaussian_second_moment
        _ = 2 * (q:ℝ) := by
          rw [Finset.sum_const, Finset.card_fin]
          ring

theorem scaled_noise_radius_mean {q : ℕ} {S : ℝ} (hS : 0 < S) :
    ∫ w : Space q, r2 (Real.sqrt (S/2) • w) ∂noiseMeasure q = S * (q:ℝ) := by
  have hscale : (Real.sqrt (S/2))^2 = S/2 := by
    rw [Real.sq_sqrt (by positivity)]
  calc
    _ = (Real.sqrt (S/2))^2 * ∫ w : Space q, r2 w ∂noiseMeasure q := by
      calc
        _ = ∫ w : Space q, (Real.sqrt (S/2))^2 * r2 w ∂noiseMeasure q := by
          apply integral_congr_ae
          filter_upwards with w
          rw [r2_smul]
        _ = _ := integral_const_mul _ _
    _ = (Real.sqrt (S/2))^2 * (2 * (q:ℝ)) := by rw [noise_radius_mean]
    _ = S * (q:ℝ) := by rw [hscale]; ring

theorem scaled_noise_radius_variance {q : ℕ} {S : ℝ} (hS : 0 < S) :
    Var[fun w : Space q => r2 (Real.sqrt (S/2) • w); noiseMeasure q] =
      2 * (q:ℝ) * S^2 := by
  have hscale : (Real.sqrt (S/2))^2 = S/2 := by
    rw [Real.sq_sqrt (by positivity)]
  calc
    Var[fun w : Space q => r2 (Real.sqrt (S/2) • w); noiseMeasure q] =
        (Real.sqrt (S/2))^4 * Var[fun w : Space q => r2 w; noiseMeasure q] := by
      calc
        _ = Var[fun w : Space q => (Real.sqrt (S/2))^2 * r2 w; noiseMeasure q] := by
          congr 1
          ext w
          rw [r2_smul]
        _ = (Real.sqrt (S/2))^4 * Var[fun w : Space q => r2 w; noiseMeasure q] := by
          rw [variance_const_mul]
          ring
    _ = 2 * (q:ℝ) * S^2 := by
      rw [show (Real.sqrt (S/2))^4 = ((Real.sqrt (S/2))^2)^2 by ring,
        hscale, noise_radius_variance]
      ring

theorem radial_noise_residual_risk {q : ℕ} {S : ℝ} (hS : 0 < S) :
    ∫ w : Space q,
      ((r2 (Real.sqrt (S/2) • w) - S * (q:ℝ))/2)^2 ∂noiseMeasure q =
        S^2 * (q:ℝ) / 2 := by
  have hm := scaled_noise_radius_mean (q:=q) hS
  have hv := scaled_noise_radius_variance (q:=q) hS
  rw [variance_eq_integral (X := fun w : Space q => r2 (Real.sqrt (S/2) • w))
    (μ := noiseMeasure q) (by unfold r2; fun_prop)] at hv
  rw [hm] at hv
  calc
    _ = (1/4) * ∫ w : Space q,
        (r2 (Real.sqrt (S/2) • w) - S * (q:ℝ))^2 ∂noiseMeasure q := by
      calc
        _ = ∫ w : Space q, (1/4) *
            (r2 (Real.sqrt (S/2) • w) - S * (q:ℝ))^2 ∂noiseMeasure q := by
          apply integral_congr_ae
          filter_upwards with w
          ring
        _ = _ := by rw [integral_const_mul]
    _ = (1/4) * (2 * (q:ℝ) * S^2) := by rw [hv]
    _ = S^2 * (q:ℝ) / 2 := by ring

end ScalarRisk
end
end Landau.Sharp
