module
public import Sharp.NormalPower
public import Sharp.BridgeSines
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def sineRate (n : ℕ) : ℝ := ((n:ℝ)+1)*Real.pi
def pinWave (n : ℕ) (t : ℝ) := sineRate n * sineWave n t

theorem sineRate_pos (n : ℕ) : 0 < sineRate n := by unfold sineRate; positivity

theorem pinWave_cont (n : ℕ) : Continuous (pinWave n) := by
  unfold pinWave sineWave
  fun_prop

theorem sine_eigen (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, pinWave n t * pinKernel s t) = sineWave n s / sineRate n := by
  have hz : Real.sin (sineRate n) = 0 := by
    simpa [sineRate] using Real.sin_nat_mul_pi (n+1)
  have hn := (sineRate_pos n).ne'
  change (∫ t in (0:ℝ)..1, sineRate n * (Real.sqrt 2 * Real.sin (sineRate n * t)) *
    pinKernel s t) = Real.sqrt 2 * Real.sin (sineRate n*s) / sineRate n
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    kernel_sin hn hz hs]
  field_simp

theorem pin_orthogonal (i j : ℕ) :
    kernelPair (pinWave i) (pinWave j) = if i=j then 1 else 0 := by
  have hj := (sineRate_pos j).ne'
  have h : kernelPair (pinWave i) (pinWave j) =
      ∫ s in (0:ℝ)..1, (sineRate i / sineRate j) * (sineWave i s * sineWave j s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul, sine_eigen j hs]
    unfold pinWave
    ring
  rw [h, intervalIntegral.integral_const_mul, sine_orthogonal]
  split
  · subst i; simp [hj]
  · simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ}

def pinCoeff (X : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∫ t in (0:ℝ)..1, pinWave n t * X t ω

theorem pin_coefficients (hX : IsGaussianProcess X P)
    (hx : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, X t ω ∂P) = 0)
    (hk : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, cov[X s, X t; P] = pinKernel s t) :
    NormalCoeffs (pinCoeff X) P := by
  have h (N : ℕ) := process_normal_pi hX hx h0 hk
    (U := fun i : Fin N => pinWave i.val) (fun i => pinWave_cont _) (by
      intro i j
      rw [pin_orthogonal]
      simp [Fin.val_inj])
  exact ⟨fun n => (h n).1, fun n => (h n).2⟩

end
end Landau.Sharp
