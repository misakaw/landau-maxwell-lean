module
public import Sharp.ScalarRisk29FrameLinear
public import Sharp.ScalarRisk29RadialMemLp
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ScalarRisk

private theorem r2_eq_dotProduct {q : ℕ} (v : Space q) : r2 v = v ⬝ᵥ v := by
  simp [r2, dotProduct, pow_two]

private theorem r2_add_formula {q : ℕ} (u v : Space q) :
    r2 (u+v) = r2 u + 2*(u ⬝ᵥ v) + r2 v := by
  calc
    r2 (u+v) = (u+v) ⬝ᵥ (u+v) := r2_eq_dotProduct _
    _ = u ⬝ᵥ u + 2*(u ⬝ᵥ v) + v ⬝ᵥ v := by
      simp only [dotProduct_add, add_dotProduct]
      rw [dotProduct_comm v u]
      ring
    _ = r2 u + 2*(u ⬝ᵥ v) + r2 v := by rw [← r2_eq_dotProduct u, ← r2_eq_dotProduct v]

theorem frame_radial_inner {q : ℕ} {k : Fin (q+1)} {S : ℝ}
    (x : Space (q+1)) (hx : x k = 0) (hS : 0 < S) (O : FrameLaw.Frame k) :
    ∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w -
        radialPredictor q S (r2 x) (observation S O x w))^2 ∂noiseMeasure q =
      S^2 * (q:ℝ) / 2 := by
  let u := direction O x
  let R := r2 x
  let η : Space q → Space q := fun w => Real.sqrt (S/2) • w
  have hu : r2 u = R := by simpa [u,R] using direction_norm_sq O x hx
  have hpoint : ∀ w : Space q,
      u ⬝ᵥ (u+η w) - radialPredictor q S R (u+η w) =
        - (r2 (η w) - S*(q:ℝ))/2 := by
    intro w
    have he : r2 (u+η w) = r2 u + 2*(u ⬝ᵥ η w) + r2 (η w) := r2_add_formula u (η w)
    rw [radialPredictor, ← r2_eq_dotProduct (u + η w), he, hu]
    rw [dotProduct_add, ← r2_eq_dotProduct u, hu]
    dsimp [R]
    ring
  have hmem := scaled_radial_residual_memLp (q:=q) hS
  have hsq : Integrable (fun w : Space q =>
      ((r2 (η w) - S*(q:ℝ))/2)^2) (noiseMeasure q) := by
    simpa [η] using hmem.integrable_sq
  have hInt : Integrable (fun w : Space q =>
      (u ⬝ᵥ (u+η w) - radialPredictor q S R (u+η w))^2) (noiseMeasure q) := by
    refine hsq.congr (ae_of_all _ fun w => ?_)
    change ((r2 (η w) - S*(q:ℝ))/2)^2 =
      (u ⬝ᵥ (u+η w) - radialPredictor q S R (u+η w))^2
    rw [hpoint w]
    ring
  calc
    _ = ∫ w : Space q, ((r2 (η w) - S*(q:ℝ))/2)^2 ∂noiseMeasure q := by
      apply integral_congr_ae
      filter_upwards with w
      change (u ⬝ᵥ (u+η w) - radialPredictor q S R (u+η w))^2 =
        ((r2 (η w) - S*(q:ℝ))/2)^2
      rw [hpoint w]
      ring
    _ = S^2 * (q:ℝ) / 2 := by
      simpa [η] using radial_noise_residual_risk (q:=q) hS

theorem frame_radial_risk {q : ℕ} {k : Fin (q+1)} {_T S : ℝ}
    {μ : Measure (FrameLaw.Frame k)} [IsProbabilityMeasure μ]
    (x : Space (q+1)) (hx : x k = 0) (hS : 0 < S) :
    ∫ O, ∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w -
        radialPredictor q S (r2 x) (observation S O x w))^2
      ∂noiseMeasure q ∂μ = S^2 * (q:ℝ) / 2 := by
  have hi : ∀ O : FrameLaw.Frame k,
      Integrable (fun w : Space q =>
        (direction O x ⬝ᵥ observation S O x w -
          radialPredictor q S (r2 x) (observation S O x w))^2) (noiseMeasure q) := by
    intro O
    let u := direction O x
    let η : Space q → Space q := fun w => Real.sqrt (S/2) • w
    have hu : r2 u = r2 x := direction_norm_sq O x hx
    have hpoint : ∀ w : Space q,
        u ⬝ᵥ (u+η w) - radialPredictor q S (r2 x) (u+η w) =
          - (r2 (η w) - S*(q:ℝ))/2 := by
      intro w
      have he := r2_add_formula u (η w)
      rw [radialPredictor, ← r2_eq_dotProduct (u + η w), he, hu]
      rw [dotProduct_add, ← r2_eq_dotProduct u, hu]
      ring
    have hmem := scaled_radial_residual_memLp (q:=q) hS
    have hsq : Integrable (fun w : Space q =>
        ((r2 (η w) - S*(q:ℝ))/2)^2) (noiseMeasure q) := by
      simpa [η] using hmem.integrable_sq
    have hInt : Integrable (fun w : Space q =>
        (u ⬝ᵥ (u+η w) - radialPredictor q S (r2 x) (u+η w))^2) (noiseMeasure q) := by
      refine hsq.congr (ae_of_all _ fun w => ?_)
      change ((r2 (η w) - S*(q:ℝ))/2)^2 =
        (u ⬝ᵥ (u+η w) - radialPredictor q S (r2 x) (u+η w))^2
      rw [hpoint w]
      ring
    simpa [u, η, observation] using hInt
  calc
    _ = ∫ O, S^2 * (q:ℝ)/2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with O
      exact frame_radial_inner x hx hS O
    _ = S^2 * (q:ℝ)/2 := by simp

end ScalarRisk
end
end Landau.Sharp
