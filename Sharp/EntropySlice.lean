module
public import Sharp.JointFactors
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {q : ℕ} {L K : ℝ} {p : ℝ → ℝ → ℝ → ℝ}

def jointEnergy (p : ℝ → ℝ → ℝ → ℝ) (z : Space q) (v : Space q × ℝ) :=
  jointDensity p z v * Real.log (jointDensity p z v)

theorem density_slice (hp : BridgeDensities p L K) (z w : Space q) :
    Integrable (fun y => jointDensity p z (w,y)) volume ∧
      (∫ y, jointDensity p z (w,y)) = gauss 2 w := by
  refine ⟨(hp.density_integrable _ _ (r2_nonneg (w+(2:ℝ) • z)) (r2_nonneg w)).const_mul (gauss 2 w), ?_⟩
  simp only [jointDensity, fiberDensity, integral_const_mul,
    hp.density_mass _ _ (r2_nonneg _) (r2_nonneg _), mul_one]

theorem energy_slice (hp : BridgeDensities p L K) (z w : Space q) :
    Integrable (fun y => jointEnergy p z (w,y)) volume ∧
      (∫ y, jointEnergy p z (w,y)) =
        marginalEnergy w - bridgeTerm (noiseEntropy p) ((2:ℝ) • z) 1 w := by
  have hf : EntropyDensity (fiberDensity p z w) :=
    bridge_density hp _ _ (r2_nonneg _) (r2_nonneg _)
  have hi : Integrable (fiberDensity p z w) :=
    hp.density_integrable _ _ (r2_nonneg _) (r2_nonneg _)
  have hm : (∫ y, fiberDensity p z w y) = 1 :=
    hp.density_mass _ _ (r2_nonneg _) (r2_nonneg _)
  have he : (fun y => jointEnergy p z (w,y)) = fun y =>
      marginalEnergy w * fiberDensity p z w y + gauss 2 w * lineEnergy (fiberDensity p z w) y := by
    funext y
    simp only [jointEnergy, jointDensity, marginalEnergy, lineEnergy,
      Real.log_mul (gauss_pos w (by norm_num : (0:ℝ)<2)).ne' (hf.positive y).ne']
    ring
  rw [he]
  have h₁ := hi.const_mul (marginalEnergy w)
  have h₂ := hf.finite.const_mul (gauss 2 w)
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, hm]
  simp [bridgeTerm, noiseEntropy, lineEntropy, fiberDensity, sub_eq_add_neg]

end
end Landau.Sharp
