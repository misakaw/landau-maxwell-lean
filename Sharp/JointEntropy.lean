module
public import Sharp.JointEnergy
public import Sharp.EntropySlice
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {q : ℕ} {L K : ℝ} {p : ℝ → ℝ → ℝ → ℝ}

def jointEntropy (ρ : Measure (Space q × ℝ)) :=
  -(∫ v, (ρ.rnDeriv volume v).toReal * Real.log (ρ.rnDeriv volume v).toReal)

theorem joint_finite (hp : BridgeDensities p L K) (z : Space q) :
    Integrable (jointEnergy p z) volume := by
  have h₁ : Integrable (fun w => ∫ y, jointDensity p z (w,y)) := by
    simp_rw [fun w => (density_slice hp z w).2]
    exact integrable_gauss q (by norm_num)
  have h₂ : Integrable (fun w => ∫ y, jointEnergy p z (w,y)) := by
    simp_rw [fun w => (energy_slice hp z w).2]
    exact (marginal_finite q).sub (bridge_finite hp _ _)
  exact joint_energy_integrable (jointDensity_meas hp z) (jointDensity_pos hp z)
    (jointDensity_bound hp z) (fun w => (density_slice hp z w).1)
    (fun w => (energy_slice hp z w).1) h₁ h₂

theorem joint_factorization (hp : BridgeDensities p L K) (z : Space q) :
    jointEntropy (volume.withDensity (fun v => ENNReal.ofReal (jointDensity p z v))) =
      (∫ w, bridgeTerm (noiseEntropy p) ((2:ℝ) • z) 1 w) -
        ∫ w : Space q, marginalEnergy w := by
  have hm : Measurable (fun v => ENNReal.ofReal (jointDensity p z v)) :=
    ENNReal.measurable_ofReal.comp (jointDensity_meas hp z)
  have he : jointEntropy (volume.withDensity (fun v => ENNReal.ofReal (jointDensity p z v))) =
      -(∫ v, jointEnergy p z v) := by
    unfold jointEntropy
    congr 1
    apply integral_congr_ae
    filter_upwards [Measure.rnDeriv_withDensity volume hm] with v hv
    rw [hv, ENNReal.toReal_ofReal (jointDensity_pos hp z v).le]
    rfl
  rw [he]
  change -(∫ v, jointEnergy p z v ∂(volume.prod volume)) = _
  rw [integral_prod _ (show Integrable (jointEnergy p z) (volume.prod volume) from joint_finite hp z)]
  simp_rw [fun w => (energy_slice hp z w).2]
  rw [integral_sub (marginal_finite q) (bridge_finite hp _ _), neg_sub]

end
end Landau.Sharp
