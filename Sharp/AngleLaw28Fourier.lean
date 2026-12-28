module
public import Sharp.AngleLaw28Balance
public import Sharp.Arc28Step
public import Landau.WalkUniform
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Arc

def frequencyState (k : Space 2) : State := fun
  | .zr => k 0
  | .zi => k 1
  | _ => 0

def frequencyUpdate (h e : ℝ) (k : Space 2) : Space 2 := fun i =>
  if i = 0 then (1-h)^2*k 0-e*(1-h)*k 1
  else (1-h)^2*k 1+e*(1-h)*k 0

theorem step_frequency_zr (q h e : ℝ) (k : Space 2) :
    step q h e (frequencyState k) .zr = frequencyUpdate h e k 0 := by
  simp [step,jets,frequencyState,frequencyUpdate,Jet.eval,r₁,i₁]
  ring

theorem step_frequency_zi (q h e : ℝ) (k : Space 2) :
    step q h e (frequencyState k) .zi = frequencyUpdate h e k 1 := by
  simp [step,jets,frequencyState,frequencyUpdate,Jet.eval,r₁,i₁]
  ring

def boolSign : Bool → ℝ
  | true => 1
  | false => -1

def angleFrequencyStep (v : ℝ) (b : Bool) (k : Space 2) : Space 2 :=
  frequencyUpdate (1-v) (boolSign b*Real.sqrt (1-v^2)) k

theorem angleFrequencyStep_eq (v : ℝ) (b : Bool) (k : Space 2) :
    (angleFrequencyStep v b k) 0 = v^2*k 0-boolSign b*v*Real.sqrt (1-v^2)*k 1 ∧
    (angleFrequencyStep v b k) 1 = v^2*k 1+boolSign b*v*Real.sqrt (1-v^2)*k 0 := by
  constructor
  · change (1-(1-v))^2*k 0 - (boolSign b*Real.sqrt (1-v^2))*(1-(1-v))*k 1 = _
    ring
  · change (1-(1-v))^2*k 1 + (boolSign b*Real.sqrt (1-v^2))*(1-(1-v))*k 0 = _
    ring

theorem step_angle_frequency_zr (q v : ℝ) (b : Bool) (k : Space 2) :
    step q (1-v) (boolSign b*Real.sqrt ((1-v)*(2-(1-v))))
      (frequencyState k) .zr = (angleFrequencyStep v b k) 0 := by
  rw [step_frequency_zr]
  rw [show (1-v)*(2-(1-v)) = 1-v^2 by ring]
  rfl

theorem step_angle_frequency_zi (q v : ℝ) (b : Bool) (k : Space 2) :
    step q (1-v) (boolSign b*Real.sqrt ((1-v)*(2-(1-v))))
      (frequencyState k) .zi = (angleFrequencyStep v b k) 1 := by
  rw [step_frequency_zi]
  rw [show (1-v)*(2-(1-v)) = 1-v^2 by ring]
  rfl

end Arc

open Arc

abbrev BoolPattern (N : ℕ) := Fin N → Bool

def patternMean {N : ℕ} (F : BoolPattern N → ℂ) : ℂ :=
  (Fintype.card (BoolPattern N) : ℂ)⁻¹ * ∑ σ, F σ

theorem patternMean_const_mul {N : ℕ} (c : ℂ) (F : BoolPattern N → ℂ) :
    patternMean (fun σ => c*F σ) = c*patternMean F := by
  simp only [patternMean]
  rw [← Finset.mul_sum]
  ring

def patternSplit (N : ℕ) : BoolPattern (N+1) ≃ Bool × BoolPattern N where
  toFun σ := (σ 0, fun i => σ i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv σ := by
    funext i
    cases i using Fin.cases <;> rfl
  right_inv p := by
    rcases p with ⟨b,σ⟩
    rfl

theorem patternMean_succ {N : ℕ} (F : BoolPattern (N+1) → ℂ) :
    patternMean F =
      (patternMean (fun σ : BoolPattern N => F (Fin.cons true σ)) +
        patternMean (fun σ : BoolPattern N => F (Fin.cons false σ)))/2 := by
  classical
  let e := patternSplit N
  have hsum : (∑ σ : BoolPattern (N+1), F σ) =
      ∑ p : Bool × BoolPattern N, F (Fin.cons p.1 p.2) := by
    exact Fintype.sum_equiv e F (fun p => F (Fin.cons p.1 p.2)) (by
      intro σ
      have he := e.left_inv σ
      exact congrArg F he.symm)
  have hcard : Fintype.card (BoolPattern (N+1)) =
      2*Fintype.card (BoolPattern N) := by
    calc
      Fintype.card (BoolPattern (N+1)) = Fintype.card (Bool × BoolPattern N) :=
        Fintype.card_congr e
      _ = 2*Fintype.card (BoolPattern N) := by simp
  unfold patternMean
  rw [hsum,Fintype.sum_prod_type,hcard]
  simp only [Fintype.sum_bool]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  ring

def angularNoiseCovariance (v R δ : ℝ) : Space 2 := fun i =>
  if i = 0 then 1-v^2-(1-δ)*R*(v^2-v^8)/3
  else 1-v^2+(1-δ)*R*(v^2-v^8)/3

theorem angularNoiseCovariance_sum (v R δ : ℝ) :
    angularNoiseCovariance v R δ 0 + angularNoiseCovariance v R δ 1 = 2*(1-v^2) := by
  simp [angularNoiseCovariance]
  ring

def gaussianFourierFactor (Q k : Space 2) : ℂ :=
  Complex.exp (((-(Q 0*k 0^2+Q 1*k 1^2)/2:ℝ):ℂ))

def fourierStep (v : ℝ) (Q : Space 2) (φ : Space 2 → ℂ) (k : Space 2) : ℂ :=
  gaussianFourierFactor Q k *
    ((φ (angleFrequencyStep v true k)+φ (angleFrequencyStep v false k))/2)

def finiteFourierPath :
    (N : ℕ) → (Fin N → ℝ) → (Fin N → Space 2) → BoolPattern N →
      (Space 2 → ℂ) → Space 2 → ℂ
  | 0,_,_,_,φ,k => φ k
  | N+1, v, Q, ε, φ, k =>
      gaussianFourierFactor (Q 0) k *
        finiteFourierPath N (fun i => v i.succ) (fun i => Q i.succ)
          (fun i => ε i.succ) φ (angleFrequencyStep (v 0) (ε 0) k)

def finiteFourier (N : ℕ) (v : Fin N → ℝ) (Q : Fin N → Space 2)
    (φ : Space 2 → ℂ) (k : Space 2) : ℂ :=
  patternMean (fun ε => finiteFourierPath N v Q ε φ k)

theorem finiteFourierPath_succ (N : ℕ) (v : Fin (N+1) → ℝ)
    (Q : Fin (N+1) → Space 2) (ε : BoolPattern N) (b : Bool)
    (φ : Space 2 → ℂ) (k : Space 2) :
    finiteFourierPath (N+1) v Q (Fin.cons b ε) φ k =
      gaussianFourierFactor (Q 0) k *
        finiteFourierPath N (fun i => v i.succ) (fun i => Q i.succ) ε φ
          (angleFrequencyStep (v 0) b k) := by
  rfl

theorem finiteFourier_succ (N : ℕ) (v : Fin (N+1) → ℝ)
    (Q : Fin (N+1) → Space 2) (φ : Space 2 → ℂ) (k : Space 2) :
    finiteFourier (N+1) v Q φ k =
      fourierStep (v 0) (Q 0)
        (finiteFourier N (fun i => v i.succ) (fun i => Q i.succ) φ) k := by
  unfold finiteFourier
  rw [patternMean_succ]
  rw [show (fun σ : BoolPattern N =>
      finiteFourierPath (N+1) v Q (Fin.cons true σ) φ k) =
      (fun σ => gaussianFourierFactor (Q 0) k *
        finiteFourierPath N (fun i => v i.succ) (fun i => Q i.succ) σ φ
          (angleFrequencyStep (v 0) true k)) by
        funext σ; exact finiteFourierPath_succ N v Q σ true φ k]
  rw [show (fun σ : BoolPattern N =>
      finiteFourierPath (N+1) v Q (Fin.cons false σ) φ k) =
      (fun σ => gaussianFourierFactor (Q 0) k *
        finiteFourierPath N (fun i => v i.succ) (fun i => Q i.succ) σ φ
          (angleFrequencyStep (v 0) false k)) by
        funext σ; exact finiteFourierPath_succ N v Q σ false φ k]
  rw [patternMean_const_mul,patternMean_const_mul]
  unfold fourierStep
  ring

end
end Landau.Sharp
