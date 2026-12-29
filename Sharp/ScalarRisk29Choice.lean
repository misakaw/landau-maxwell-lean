module
public import Sharp.ScalarRisk29LinearIntegrable
public import Sharp.ScalarRisk29FrameRadial
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ScalarRisk

theorem frame_radial_integrable {q : ℕ} {k : Fin (q+1)} {S : ℝ}
    (x : Space (q+1)) (hx : x k = 0) (hS : 0 < S) (O : FrameLaw.Frame k) :
    Integrable (fun w : Space q =>
      (direction O x ⬝ᵥ observation S O x w -
        radialPredictor q S (r2 x) (observation S O x w))^2) (noiseMeasure q) := by
  let u := direction O x
  let η : Space q → Space q := fun w => Real.sqrt (S/2) • w
  have hu : r2 u = r2 x := direction_norm_sq O x hx
  have hr2 (v : Space q) : r2 v = v ⬝ᵥ v := by
    simp [r2, dotProduct, pow_two]
  have hpoint : ∀ w : Space q,
      u ⬝ᵥ (u+η w) - radialPredictor q S (r2 x) (u+η w) =
        - (r2 (η w) - S*(q:ℝ))/2 := by
    intro w
    have hdot (a b : Space q) : r2 (a+b) = r2 a + 2*(a ⬝ᵥ b) + r2 b := by
      calc
        r2 (a+b) = (a+b) ⬝ᵥ (a+b) := hr2 _
        _ = a ⬝ᵥ a + 2*(a ⬝ᵥ b) + b ⬝ᵥ b := by
          simp only [dotProduct_add, add_dotProduct]
          rw [dotProduct_comm b a]
          ring
        _ = r2 a + 2*(a ⬝ᵥ b) + r2 b := by rw [← hr2 a, ← hr2 b]
    rw [radialPredictor, ← hr2 (u+η w), hdot, hu]
    rw [dotProduct_add, ← hr2 u, hu]
    ring
  have hm := scaled_radial_residual_memLp (q:=q) hS
  have hsquare : Integrable (fun w : Space q =>
      ((r2 (η w) - S*(q:ℝ))/2)^2) (noiseMeasure q) := by
    simpa [η] using hm.integrable_sq
  have hI : Integrable (fun w : Space q =>
      (u ⬝ᵥ (u+η w) - radialPredictor q S (r2 x) (u+η w))^2) (noiseMeasure q) := by
    refine hsquare.congr (ae_of_all _ fun w => ?_)
    change ((r2 (η w) - S*(q:ℝ))/2)^2 =
      (u ⬝ᵥ (u+η w) - radialPredictor q S (r2 x) (u+η w))^2
    rw [hpoint w]
    ring
  simpa [u, η, observation] using hI

theorem frame_predictor_choice {q : ℕ} {k : Fin (q+1)} {T S : ℝ}
    (hq : 0 < q) (hS : 0 < S)
    {μ : Measure (FrameLaw.Frame k)} [IsProbabilityMeasure μ]
    (ho : FrameLaw.Axes T μ) (x : Space (q+1)) (hx : x k = 0) :
    ∃ g : Space q → ℝ, Continuous g ∧
      ∃ A : ℝ,
        A ≤ S*r2 x*(1-(Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T)^2) +
          (Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T)^2 * r2 x^2 *
            Vista.deviation (Dual.SplitHeat.BeamModel.beta (q+1)) T ∧
        A ≤ S^2/(2*Dual.SplitHeat.BeamModel.beta (q+1)) ∧
        Integrable (fun O => ∫ w : Space q,
          (direction O x ⬝ᵥ observation S O x w - g (observation S O x w))^2
          ∂noiseMeasure q) μ ∧
        (∫ O, ∫ w : Space q,
          (direction O x ⬝ᵥ observation S O x w - g (observation S O x w))^2
          ∂noiseMeasure q ∂μ) ≤ A ∧
        ∀ O : FrameLaw.Frame k, Integrable (fun w : Space q =>
          (direction O x ⬝ᵥ observation S O x w - g (observation S O x w))^2)
          (noiseMeasure q) := by
  let ρ := Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T
  let R := r2 x
  let ξ := Tangent.side k x
  let L := S*R*(1-ρ^2) + ρ^2*R^2*Vista.deviation (Dual.SplitHeat.BeamModel.beta (q+1)) T
  let Q := S^2*(q:ℝ)/2
  let g : Space q → ℝ := if L ≤ Q then linearPredictor ρ R ξ else radialPredictor q S R
  let A : ℝ := min L Q
  have hlin := frame_linear_integrable (T:=T) (S:=S) (μ:=μ) x hx hS
  have hlinRisk := frame_linear_risk ho x hx hS
  have hrad : ∀ O : FrameLaw.Frame k, Integrable (fun w : Space q =>
      (direction O x ⬝ᵥ observation S O x w -
        radialPredictor q S R (observation S O x w))^2) (noiseMeasure q) := by
    intro O
    exact frame_radial_integrable x hx hS O
  have hradRisk : ∀ O : FrameLaw.Frame k, ∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w -
        radialPredictor q S R (observation S O x w))^2 ∂noiseMeasure q = Q := by
    intro O
    simpa [Q, R] using frame_radial_inner x hx hS O
  have hlinOuter : ∫ O, ∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w -
        linearPredictor ρ R ξ (observation S O x w))^2 ∂noiseMeasure q ∂μ = L := by
    simpa [ρ, R, ξ, L] using hlinRisk
  have hradOuter : ∫ O, ∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w -
        radialPredictor q S R (observation S O x w))^2 ∂noiseMeasure q ∂μ = Q := by
    calc
      _ = ∫ O, Q ∂μ := by
        apply integral_congr_ae
        filter_upwards with O
        exact hradRisk O
      _ = Q := by simp [Q]
  have houterRad : Integrable (fun O : FrameLaw.Frame k => ∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w -
        radialPredictor q S R (observation S O x w))^2 ∂noiseMeasure q) μ := by
    refine (integrable_const Q).congr (ae_of_all μ fun O => ?_)
    exact (hradRisk O).symm
  have hg : Continuous g := by
    dsimp [g]
    split_ifs
    · exact linearPredictor_continuous ρ R ξ
    · exact radialPredictor_continuous q S R
  have hpoint : ∀ O : FrameLaw.Frame k,
      ∫ w : Space q,
        (direction O x ⬝ᵥ observation S O x w - g (observation S O x w))^2
        ∂noiseMeasure q =
      if L ≤ Q then ∫ w : Space q,
        (direction O x ⬝ᵥ observation S O x w -
          linearPredictor ρ R ξ (observation S O x w))^2 ∂noiseMeasure q else Q := by
    intro O
    by_cases h : L ≤ Q
    · simp [g, h]
    · simp [g, h, hradRisk O]
  have hchosenInt : Integrable (fun O : FrameLaw.Frame k => ∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w - g (observation S O x w))^2
      ∂noiseMeasure q) μ := by
    by_cases h : L ≤ Q
    · have heq : (fun O : FrameLaw.Frame k => ∫ w : Space q,
          (direction O x ⬝ᵥ observation S O x w - g (observation S O x w))^2
          ∂noiseMeasure q) = fun O => ∫ w : Space q,
          (direction O x ⬝ᵥ observation S O x w -
            linearPredictor ρ R ξ (observation S O x w))^2 ∂noiseMeasure q := by
        funext O
        rw [hpoint O]
        simp [h]
      rw [heq]
      exact hlin.1
    · have heq : (fun O : FrameLaw.Frame k => ∫ w : Space q,
          (direction O x ⬝ᵥ observation S O x w - g (observation S O x w))^2
          ∂noiseMeasure q) = fun O => ∫ w : Space q,
          (direction O x ⬝ᵥ observation S O x w -
            radialPredictor q S R (observation S O x w))^2 ∂noiseMeasure q := by
        funext O
        rw [hpoint O]
        simp [h, hradRisk O]
      rw [heq]
      exact houterRad
  have hchosenRisk : (∫ O, ∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w - g (observation S O x w))^2
      ∂noiseMeasure q ∂μ) = A := by
    by_cases h : L ≤ Q
    · rw [show (fun O : FrameLaw.Frame k => ∫ w : Space q,
          (direction O x ⬝ᵥ observation S O x w - g (observation S O x w))^2
          ∂noiseMeasure q) = fun O => ∫ w : Space q,
          (direction O x ⬝ᵥ observation S O x w -
            linearPredictor ρ R ξ (observation S O x w))^2 ∂noiseMeasure q from by
          funext O; simp [g,h]]
      rw [hlinOuter]
      change L = min L Q
      exact (min_eq_left h).symm
    · rw [show (fun O : FrameLaw.Frame k => ∫ w : Space q,
          (direction O x ⬝ᵥ observation S O x w - g (observation S O x w))^2
          ∂noiseMeasure q) = fun _ : FrameLaw.Frame k => Q from by
          funext O; simp [g,h,hradRisk O]]
      have hconst : ∫ O : FrameLaw.Frame k, Q ∂μ = Q := by simp
      rw [hconst]
      change Q = min L Q
      exact (min_eq_right (le_of_not_ge h)).symm
  have hj : Dual.SplitHeat.BeamModel.beta (q+1) = 1/(q:ℝ) := by
    simpa using ShadowLaw.beta_eq q
  have hQ : Q = S^2/(2*Dual.SplitHeat.BeamModel.beta (q+1)) := by
    rw [hj]
    have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
    field_simp
    ring
  refine ⟨g, hg, A, ?_, ?_, hchosenInt, ?_, ?_⟩
  · exact (min_le_left _ _)
  · rw [← hQ]
    exact min_le_right _ _
  · rw [hchosenRisk]
  · intro O
    by_cases h : L ≤ Q
    · simpa [g, h] using hlin.2 O
    · simpa [g, h] using hrad O

end ScalarRisk
end
end Landau.Sharp
