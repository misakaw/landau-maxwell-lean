module
public import Sharp.Pulse28Cost
public import Sharp.Pulse28Flip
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

/-- The normalized one-step change of the wave, continuously extended to
step zero. The arguments are the diffusivity, physical time, step,
frequency and starting velocity. -/
def symbol (δ t τ : ℝ) (k X : Space 2) : ℂ :=
  wave (phase k X)*rate τ (cost δ t τ k) (phase k X) (phase (rotateFreq k) X)

theorem step_change (δ t : ℝ) (hτ : 0 ≤ τ) (k X : Space 2) :
    fourierStep (speed τ) (angularNoiseCovariance (speed τ) (Real.exp (-8*t)) δ)
      (pointFourier X) k - pointFourier X k = (τ:ℂ)*symbol δ t τ k X := by
  have h := cost_noise δ t τ k
  dsimp only at h
  rw [fourierStep,paired,gaussianFourierFactor,h,symbol,mul_left_comm (τ:ℂ),rate_id hτ]
  change _ - wave (phase k X) = _
  rw [Complex.ofReal_exp]
  ring

theorem symbol_zero (δ t : ℝ) (k X : Space 2) :
    symbol δ t 0 k X = (cosinePolarSymbol (PlaneTilt.matrix 0 δ t) k X:ℂ)+
      Complex.I*(sinePolarSymbol (PlaneTilt.matrix 0 δ t) k X:ℂ) := by
  rw [symbol,rate_zero,wave_split,cost_zero,cosinePolarSymbol,sinePolarSymbol]
  push_cast
  linear_combination -(2*(phase k X:ℂ)*Complex.sin (phase k X))*Complex.I_sq

theorem symbol_bound (hd : δ ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hk : frequencyEnergy k ≤ R) (X : Space 2) :
    ‖symbol δ t τ k X‖ ≤ (1+2*R)*(1+r2 X) := by
  rw [symbol,norm_mul,wave_norm,one_mul]
  have hc := cost_range hd ht hτ k
  have he : frequencyEnergy (rotateFreq k) = frequencyEnergy k := by
    simp [rotateFreq,frequencyEnergy,add_comm]
  have hh := phase_sq_bound k X
  have hz := phase_sq_bound (rotateFreq k) X
  change _ ≤ frequencyEnergy (rotateFreq k) * r2 X at hz
  rw [he] at hz
  change _ ≤ frequencyEnergy k * r2 X at hh
  apply (rate_bound hτ hc.1 _ _).trans
  have hp : 2*|phase k X| ≤ 1+frequencyEnergy k*r2 X := by
    nlinarith only [hh,sq_abs (phase k X),sq_nonneg (|phase k X|-1)]
  linarith only [hc.2,hp,hz,hk,r2_nonneg X,mul_le_mul_of_nonneg_right hk (r2_nonneg X)]

theorem symbol_cont {E : Type*} [TopologicalSpace E] {T U : E → ℝ} {K V : E → Space 2}
    (δ : ℝ) (ht : Continuous T) (hu : Continuous U) (hk : Continuous K) (hv : Continuous V) :
    Continuous (fun X => symbol δ (T X) (U X) (K X) (V X)) := by
  apply Continuous.mul
  · exact wave_cont.comp (show Continuous (fun X => phase (K X) (V X)) by
      simp only [AngleLaw28.phase]; fun_prop)
  apply rate_cont hu
  · unfold cost bias speed
    fun_prop
  · simp only [AngleLaw28.phase]
    fun_prop
  simp [AngleLaw28.phase,rotateFreq]
  fun_prop

#print axioms step_change
#print axioms symbol_zero
#print axioms symbol_bound
#print axioms symbol_cont

end Pulse

end
end Landau.Sharp
