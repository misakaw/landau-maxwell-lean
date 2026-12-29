module
public import Sharp.ScalarRisk29FrameLinear
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ScalarRisk

theorem linear_error_integrable {q : ℕ} {S ρ R : ℝ} (hS : 0 < S)
    (u ξ : Space q) (hu : r2 u = R) :
    Integrable (fun w : Space q =>
      (u ⬝ᵥ (u + Real.sqrt (S/2) • w) -
        (ρ * (ξ ⬝ᵥ (u + Real.sqrt (S/2) • w)) + R*(1-ρ^2)))^2)
      (noiseMeasure q) := by
  let C : ℝ := ρ*(ρ*R-ξ ⬝ᵥ u)
  let a : Space q := u-ρ•ξ
  let z : Space q → ℝ := fun w => a ⬝ᵥ (Real.sqrt (S/2) • w)
  have hz : MemLp z 2 (noiseMeasure q) := by
    simpa [z,a] using scaled_noise_linear_memLp hS (u-ρ•ξ)
  have hC : MemLp (fun _ : Space q => C) 2 (noiseMeasure q) := memLp_const C
  have hsum : MemLp (fun w : Space q => C+z w) 2 (noiseMeasure q) := hC.add hz
  have hsquare : Integrable (fun w : Space q => (C+z w)^2) (noiseMeasure q) :=
    hsum.integrable_sq
  refine hsquare.congr (ae_of_all _ fun w => ?_)
  change (C+z w)^2 =
    (u ⬝ᵥ (u + Real.sqrt (S/2) • w) -
      (ρ * (ξ ⬝ᵥ (u + Real.sqrt (S/2) • w)) + R*(1-ρ^2)))^2
  rw [linear_error_decomposition ρ R u ξ (Real.sqrt (S/2) • w) hu]

theorem frame_linear_integrable {q : ℕ} {k : Fin (q+1)} {T S : ℝ}
    {μ : Measure (FrameLaw.Frame k)} [IsProbabilityMeasure μ]
    (x : Space (q+1)) (hx : x k = 0) (hS : 0 < S) :
    Integrable (fun O => ∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w -
        linearPredictor (Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T)
          (r2 x) (Tangent.side k x) (observation S O x w))^2
      ∂noiseMeasure q) μ ∧
    ∀ O : FrameLaw.Frame k, Integrable (fun w : Space q =>
      (direction O x ⬝ᵥ observation S O x w -
        linearPredictor (Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T)
          (r2 x) (Tangent.side k x) (observation S O x w))^2) (noiseMeasure q) := by
  let ρ := Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T
  let R := r2 x
  let ξ := Tangent.side k x
  let u : FrameLaw.Frame k → Space q := fun O => direction O x
  have hfirst : ∀ O : FrameLaw.Frame k, Integrable (fun w : Space q =>
      (direction O x ⬝ᵥ observation S O x w - linearPredictor ρ R ξ
        (observation S O x w))^2) (noiseMeasure q) := by
    intro O
    simpa [ρ, R, ξ, u, observation, linearPredictor] using
      (linear_error_integrable hS (direction O x) (Tangent.side k x)
        (direction_norm_sq O x hx))
  have hc1 : Continuous (fun O : FrameLaw.Frame k => u O ⬝ᵥ ξ) := by
    dsimp [u, direction]
    have hm := FrameLaw.continuous_matrix k
    unfold dotProduct
    fun_prop
  have hc2 : Continuous (fun O : FrameLaw.Frame k => r2 (u O - ρ • ξ)) := by
    dsimp [u, direction, r2]
    have hm := FrameLaw.continuous_matrix k
    fun_prop
  have hc3 : Continuous (fun O : FrameLaw.Frame k => (ρ*R-u O ⬝ᵥ ξ)^2) := by fun_prop
  have hcont : Continuous (fun O : FrameLaw.Frame k =>
      S*r2 (u O - ρ • ξ)+ρ^2*(ρ*R-u O ⬝ᵥ ξ)^2) :=
    (hc2.const_mul S).add (hc3.const_mul (ρ^2))
  have hEq : ∀ O : FrameLaw.Frame k, (∫ w : Space q,
      (direction O x ⬝ᵥ observation S O x w - linearPredictor ρ R ξ
        (observation S O x w))^2 ∂noiseMeasure q) =
      S*r2 (u O - ρ • ξ)+ρ^2*(ρ*R-u O ⬝ᵥ ξ)^2 := by
    intro O
    simpa [ρ, R, ξ, u, observation, linearPredictor, dotProduct_comm, add_comm] using
      (linear_error_risk (S:=S) (ρ:=ρ) (R:=R) hS (direction O x)
        (Tangent.side k x) (direction_norm_sq O x hx))
  constructor
  · have hcontInt : Integrable (fun O : FrameLaw.Frame k =>
        S*r2 (u O - ρ • ξ)+ρ^2*(ρ*R-u O ⬝ᵥ ξ)^2) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hcontInt.congr (ae_of_all μ fun O => (hEq O).symm)
  · simpa [ρ, R, ξ, u, observation, linearPredictor] using hfirst

end ScalarRisk
end
end Landau.Sharp
