module
public import Sharp.Pulse28Norm
public import Sharp.AngleLaw28Approx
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

theorem wave_add (x y : ℝ) : wave (x+y) = wave x*wave y := by
  simp only [wave,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem wave_split (x : ℝ) :
    wave x = (Real.cos x:ℂ) + Complex.I*(Real.sin x:ℂ) := by
  rw [wave,mul_comm,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  ring

theorem wave_cos (p u z : ℝ) :
    (wave (p+u-z)+wave (p+u+z))/2 =
      wave p*wave u*(Real.cos z:ℂ) := by
  rw [sub_eq_add_neg,wave_add,wave_add (p+u) z,wave_add p u,wave_split (-z),wave_split z]
  rw [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

theorem turn_eq (τ p : ℝ) : p+turn τ p = speed τ^2*p := by
  rw [turn,scaled_average]
  ring

theorem phase_plus (τ : ℝ) (k X : Space 2) :
    phase (Arc.angleFrequencyStep (speed τ) true k) X =
      phase k X + turn τ (phase k X) - angle τ (phase (rotateFreq k) X) := by
  have h := Arc.angleFrequencyStep_eq (speed τ) true k
  rw [turn_eq]
  simp [AngleLaw28.phase,h.1,h.2,angle,rotateFreq,Arc.boolSign]
  ring

theorem phase_minus (τ : ℝ) (k X : Space 2) :
    phase (Arc.angleFrequencyStep (speed τ) false k) X =
      phase k X + turn τ (phase k X) + angle τ (phase (rotateFreq k) X) := by
  have h := Arc.angleFrequencyStep_eq (speed τ) false k
  rw [turn_eq]
  simp [AngleLaw28.phase,h.1,h.2,angle,rotateFreq,Arc.boolSign]
  ring

theorem paired (τ : ℝ) (k X : Space 2) :
    (pointFourier X (Arc.angleFrequencyStep (speed τ) true k)+
      pointFourier X (Arc.angleFrequencyStep (speed τ) false k))/2 =
        wave (phase k X)*wave (turn τ (phase k X))*(Real.cos (angle τ (phase (rotateFreq k) X)):ℂ) := by
  unfold pointFourier
  rw [phase_plus,phase_minus]
  exact wave_cos _ _ _

#print axioms paired

end Pulse

end
end Landau.Sharp
