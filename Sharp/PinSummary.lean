module
public import Sharp.BrownianEnergy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

def bridgeStats (B : ℝ≥0 → Ω → ℝ) (z : ℝ) (ω : Ω) :=
  (pinEnergy (realPin B) z 0 ω, pinEnergy (realPin B) z 1 ω)

def evalStats (w : ℝ) (u : ℝ × ℝ) := (1-w)*u.1 + w*u.2 + (w^2-w)/3

theorem eval_bridgeStats {ω : Ω} (hp : Continuous (fun t => realPin B t ω)) (z w : ℝ) :
    evalStats w (bridgeStats B z ω) = pinEnergy (realPin B) z w ω := by
  have h₀ (w : ℝ) : Continuous (fun t => shiftedPin (realPin B) z w t ω ^ 2) := by
    unfold shiftedPin
    fun_prop
  have h₁ := ((h₀ 0).intervalIntegrable (μ := volume) 0 1).const_mul (1-w)
  have h₂ := ((h₀ 1).intervalIntegrable (μ := volume) 0 1).const_mul w
  have h₃ := ((show Continuous (fun t : ℝ => t^2) by fun_prop).intervalIntegrable
    (μ := volume) 0 1).const_mul (w^2-w)
  have he : (w^2-w)/3 = (w^2-w)*(∫ t in (0:ℝ)..1, t^2) := by
    rw [integral_pow]
    norm_num
    ring
  unfold evalStats bridgeStats pinEnergy
  dsimp only
  rw [he, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h₁ h₂,
    ← intervalIntegral.integral_add (h₁.add h₂) h₃]
  apply intervalIntegral.integral_congr
  intro t _
  unfold shiftedPin
  ring

def rawEnergy (B : ℝ≥0 → Ω → ℝ) (z : ℝ) (ω : Ω) : ℝ :=
  ∫ t in (0:ℝ)..1, (z + Real.sqrt 2 * B t.toNNReal ω)^2

def realEnd (B : ℝ≥0 → Ω → ℝ) (ω : Ω) := Real.sqrt 2 * B 1 ω

theorem pin_at_endpoint (B : ℝ≥0 → Ω → ℝ) (z : ℝ) (ω : Ω) :
    pinEnergy (realPin B) z (realEnd B ω) ω = rawEnergy B z ω := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  unfold shiftedPin realEnd realPin pinned
  dsimp only
  rw [Real.coe_toNNReal t ht.1]
  ring

end
end Landau.Sharp
