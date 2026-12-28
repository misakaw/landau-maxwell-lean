module
public import Sharp.Pulse28Average
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

variable {ρ : Measure (Space 2)}

def jump (δ t τ : ℝ) (φ : Space 2 → ℂ) :=
  fourierStep (speed τ) (angularNoiseCovariance (speed τ) (Real.exp (-8*t)) δ) φ

theorem jump_linear [IsFiniteMeasure ρ] (δ t τ : ℝ) (k : Space 2) :
    jump δ t τ (transform ρ) k =
      ∫ X, jump δ t τ (pointFourier X) k ∂ρ := by
  simp only [jump,fourierStep,transform,integral_const_mul,integral_div,
    integral_add (wave_integrable ρ _) (wave_integrable ρ _)]

theorem jump_integrable (ρ : Measure (Space 2)) [IsFiniteMeasure ρ] (δ t τ : ℝ)
    (k : Space 2) : Integrable (fun X => jump δ t τ (pointFourier X) k) ρ :=
  (((wave_integrable ρ (Arc.angleFrequencyStep (speed τ) true k)).add
    (wave_integrable ρ (Arc.angleFrequencyStep (speed τ) false k))).div_const 2).const_mul _

theorem jump_expected [IsFiniteMeasure ρ] (δ t : ℝ) (hτ : 0 ≤ τ) (k : Space 2) :
    jump δ t τ (transform ρ) k-transform ρ k =
      (τ:ℂ)*expected δ t τ k ρ := by
  rw [jump_linear,transform,← integral_sub (jump_integrable _ _ _ _ _) (wave_integrable _ _),
    expected,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (step_change δ t hτ k))

#print axioms jump_expected

end Pulse

end
end Landau.Sharp
