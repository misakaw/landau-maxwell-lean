module
public import Sharp.TriPulse28Step
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

theorem hot_zero (j b : Bool) (k : V) : hot j b 0 k = k := by
  simp [hot_eq (le_refl 0),signVal]

theorem phase_r2 (k : V) : phase k k = r2 k := by simp [phase,r2,sq]

theorem transpose_phase (U : TriGauss.Mat) (k x : V) :
    phase (Uᵀ *ᵥ k) x = phase k (U *ᵥ x) := by
  change (Uᵀ *ᵥ k) ⬝ᵥ x = k ⬝ᵥ (U *ᵥ x)
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]

theorem tilt_phase (θ : ℝ) (k x : V) :
    phase (tilt θ k) x = phase k (cold θ *ᵥ x) :=
  transpose_phase _ _ _

theorem tilt_r2 (θ : ℝ) (k : V) : r2 (tilt θ k) = r2 k := by
  rw [← phase_r2,tilt_phase,tilt,Matrix.mulVec_mulVec,cold_right,Matrix.one_mulVec,phase_r2]

theorem hot_r2 (j b : Bool) (hh : h ∈ Icc (0:ℝ) 1) (k : V) :
    r2 (hot j b h k) = rho h^2 * r2 k := by
  rw [← phase_r2,hot,transpose_phase,Matrix.mulVec_mulVec,letter_right _ hh,
    Matrix.smul_mulVec,Matrix.one_mulVec,← phase_r2]
  exact dotProduct_smul _ _ _

theorem phase_drift (k x : V) :
    phase (hotP false 0 k) x + phase (hotP true 0 k) x + 2 * phase (coolP 0 k) x =
      -8 * phase k x := by
  norm_num [hotP,coolP,phase,factor,amp,Fin.sum_univ_succ]
  ring

theorem phase_spread (k x : V) :
    (phase (hotZ false 0 k) x)^2 + (phase (hotZ true 0 k) x)^2 +
      2 * (phase (coolZ 0 k) x)^2 = 8 * angularFrequency k x := by
  have ht : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [hotZ,coolZ,angularFrequency,r2,phase,rho,factor,amp,order,Fin.sum_univ_succ,ht]
  linear_combination 2*(k 2*x 1-k 1*x 2)^2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

theorem spin_zero (k x : V) :
    spinRate 0 k x =
      (-2*(angularFrequency k x:ℂ) - 4*Complex.I*(phase k x:ℂ))*TriLaw.wave k x := by
  simp only [spinRate,hot_zero,half,coolRate,hotRate,ray,paired_zero]
  have h₁ := congrArg Complex.ofReal (phase_drift k x)
  have h₂ := congrArg Complex.ofReal (phase_spread k x)
  push_cast at h₁ h₂
  change _ = _ * Pulse.wave (phase k x)
  linear_combination (Pulse.wave (phase k x)*Complex.I/2)*h₁ - (Pulse.wave (phase k x)/4)*h₂

#print axioms spin_zero
#print axioms hot_r2

end TriPulse
end
end Landau.Sharp
