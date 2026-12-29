module
public import Sharp.ScalarRisk29LinearRisk
public import Sharp.ScalarRisk29Geometry
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ScalarRisk

private theorem integral_affine {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (A B C : ℝ) :
    ∫ x, (A - B*f x) + C ∂μ = A - B * ∫ x, f x ∂μ + C := by
  calc
    _ = (∫ x, A - B*f x ∂μ) + (∫ x, C ∂μ) := by
      simpa using integral_add ((integrable_const _).sub (hf.const_mul B))
        (integrable_const _)
    _ = A - B * ∫ x, f x ∂μ + C := by
      rw [integral_sub (integrable_const _) (hf.const_mul B), integral_const_mul]
      simp

theorem frame_linear_risk {q : ℕ} {k : Fin (q+1)} {T S : ℝ}
    {μ : Measure (FrameLaw.Frame k)} [IsProbabilityMeasure μ]
    (ho : FrameLaw.Axes T μ) (x : Space (q+1)) (hx : x k = 0) (hS : 0 < S) :
    ∫ O, ∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w -
        linearPredictor (Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T)
          (r2 x) (Tangent.side k x) (observation S O x w))^2
      ∂noiseMeasure q ∂μ =
        S * r2 x * (1 - (Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T)^2) +
          (Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T)^2 * (r2 x)^2 *
            Vista.deviation (Dual.SplitHeat.BeamModel.beta (q+1)) T := by
  let ρ := Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T
  let R := r2 x
  let ξ := Tangent.side k x
  let u : FrameLaw.Frame k → Space q := fun O => direction O x
  have hu : ∀ O, r2 (u O) = R := by
    intro O
    simpa [u, R] using direction_norm_sq O x hx
  have hξ : r2 ξ = R := by simpa [ξ, R] using side_radius x hx
  have hfirst : ∫ O, u O ⬝ᵥ ξ ∂μ = ρ * R := by
    simpa [ρ, R, ξ, u, direction] using axes_mean_inner ho x hx
  have hsecond : ∫ O, (u O ⬝ᵥ ξ)^2 ∂μ =
      (ρ^2 + Vista.deviation (Dual.SplitHeat.BeamModel.beta (q+1)) T) * R^2 := by
    simpa [ρ, R, ξ, u, direction] using axes_second_inner ho x hx
  have hc1 : Continuous (fun O : FrameLaw.Frame k => u O ⬝ᵥ ξ) := by
    dsimp [u, direction]
    have hm := FrameLaw.continuous_matrix k
    unfold dotProduct
    fun_prop
  have hi1 : Integrable (fun O : FrameLaw.Frame k => u O ⬝ᵥ ξ) μ :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc2 : Continuous (fun O : FrameLaw.Frame k => (u O ⬝ᵥ ξ)^2) := hc1.pow 2
  have hi2 : Integrable (fun O : FrameLaw.Frame k => (u O ⬝ᵥ ξ)^2) μ :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfirstMul :
      ∫ O, 2*ρ*R*(u O ⬝ᵥ ξ) ∂μ = 2*ρ*R * ∫ O, u O ⬝ᵥ ξ ∂μ := by
    simpa [mul_assoc] using integral_const_mul (2*ρ*R) (fun O : FrameLaw.Frame k => u O ⬝ᵥ ξ)
  have hdiff : ∫ O, r2 (u O - ρ • ξ) ∂μ = R * (1-ρ^2) := by
    have hpoint : ∀ O, r2 (u O - ρ • ξ) = R - 2*ρ*(u O ⬝ᵥ ξ) + ρ^2*R := by
      intro O
      have hu' : u O ⬝ᵥ u O = R := by simpa [r2, dotProduct, pow_two] using hu O
      have hξ' : ξ ⬝ᵥ ξ = R := by simpa [r2, dotProduct, pow_two] using hξ
      have hr2 : ∀ v : Space q, r2 v = v ⬝ᵥ v := by
        intro v
        simp [r2, dotProduct, pow_two]
      calc
        r2 (u O - ρ • ξ) = (u O - ρ • ξ) ⬝ᵥ (u O - ρ • ξ) := hr2 _
        _ = u O ⬝ᵥ u O - ρ*(ξ ⬝ᵥ u O) - ρ*(u O ⬝ᵥ ξ) + ρ^2*(ξ ⬝ᵥ ξ) := by
          simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul]
          ring
        _ = R - 2*ρ*(u O ⬝ᵥ ξ) + ρ^2*R := by rw [hu', hξ', dotProduct_comm ξ (u O)]; ring
    calc
      _ = ∫ O, R - 2*ρ*(u O ⬝ᵥ ξ) + ρ^2*R ∂μ := by
        apply integral_congr_ae
        filter_upwards with O
        exact hpoint O
      _ = R - 2*ρ * ∫ O, u O ⬝ᵥ ξ ∂μ + ρ^2*R := integral_affine hi1 R (2*ρ) (ρ^2*R)
      _ = R * (1-ρ^2) := by rw [hfirst]; ring
  have hres : ∫ O, (ρ*R - u O ⬝ᵥ ξ)^2 ∂μ =
      Vista.deviation (Dual.SplitHeat.BeamModel.beta (q+1)) T * R^2 := by
    calc
      _ = ∫ O, ρ^2*R^2 - 2*ρ*R*(u O ⬝ᵥ ξ) + (u O ⬝ᵥ ξ)^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with O
        ring
      _ = ρ^2*R^2 - 2*ρ*R * ∫ O, u O ⬝ᵥ ξ ∂μ + ∫ O, (u O ⬝ᵥ ξ)^2 ∂μ := by
        calc
          _ = (∫ O, ρ^2*R^2 - 2*ρ*R*(u O ⬝ᵥ ξ) ∂μ) +
              ∫ O, (u O ⬝ᵥ ξ)^2 ∂μ := by
            simpa using integral_add ((integrable_const _).sub
              (hi1.const_mul (2*ρ*R))) hi2
          _ = _ := by
            rw [integral_sub (integrable_const _) (hi1.const_mul (2*ρ*R))]
            rw [hfirstMul]
            simp
      _ = Vista.deviation (Dual.SplitHeat.BeamModel.beta (q+1)) T * R^2 := by
        rw [hfirst, hsecond]
        ring
  have hrisk : ∀ O, (∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w -
        linearPredictor ρ R ξ (observation S O x w))^2 ∂noiseMeasure q) =
        S*r2 (u O - ρ • ξ) + ρ^2*(ρ*R-u O ⬝ᵥ ξ)^2 := by
    intro O
    simpa [ρ, R, ξ, u, observation, linearPredictor, dotProduct_comm, add_comm] using
      (linear_error_risk (S:=S) (ρ:=ρ) (R:=R) hS (direction O x) (Tangent.side k x)
        (direction_norm_sq O x hx))
  have hcontdiff : Continuous (fun O : FrameLaw.Frame k => r2 (u O - ρ • ξ)) := by
    dsimp [u, direction, r2]
    have hm := FrameLaw.continuous_matrix k
    fun_prop
  have hcontres : Continuous (fun O : FrameLaw.Frame k => (ρ*R-u O ⬝ᵥ ξ)^2) := by
    fun_prop
  calc
    _ = ∫ O, S*r2 (u O - ρ • ξ) + ρ^2*(ρ*R-u O ⬝ᵥ ξ)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with O
      exact hrisk O
    _ = S * ∫ O, r2 (u O - ρ • ξ) ∂μ +
        ρ^2 * ∫ O, (ρ*R-u O ⬝ᵥ ξ)^2 ∂μ := by
      have hdif : Integrable (fun O : FrameLaw.Frame k => r2 (u O - ρ • ξ)) μ :=
        hcontdiff.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hresI : Integrable (fun O : FrameLaw.Frame k => (ρ*R-u O ⬝ᵥ ξ)^2) μ :=
        hcontres.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add (hdif.const_mul S) (hresI.const_mul (ρ^2)),
        integral_const_mul, integral_const_mul]
    _ = S * R * (1-ρ^2) + ρ^2 * R^2 *
        Vista.deviation (Dual.SplitHeat.BeamModel.beta (q+1)) T := by
      rw [hdiff, hres]
      ring

end ScalarRisk
end
end Landau.Sharp
