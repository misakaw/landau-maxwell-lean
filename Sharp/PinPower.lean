module
public import Sharp.PinModes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} {X : ℝ → Ω → ℝ}

theorem shifted_pin_coeff {ω : Ω} (hx : Continuous (fun t => X t ω)) (z w : ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..1, sineWave n t * shiftedPin X z w t ω)^2 =
      modePower z w n (pinCoeff X n ω) := by
  have hs : Continuous (sineWave n) := by unfold sineWave; fun_prop
  have h1 : Continuous (fun t => sineWave n t * (z+t*w)) := by fun_prop
  have h2 : Continuous (fun t => sineWave n t * (Real.sqrt 2 * X t ω)) := by fun_prop
  have h3 (t : ℝ) : sineWave n t * (Real.sqrt 2 * X t ω) =
      Real.sqrt 2 * (sineWave n t * X t ω) := by ring
  have h4 : pinCoeff X n ω =
      sineRate n * ∫ t in (0:ℝ)..1, sineWave n t * X t ω := by
    simp only [pinCoeff, pinWave, mul_assoc, intervalIntegral.integral_const_mul]
  unfold shiftedPin
  simp only [mul_add (sineWave n _) (z + _)]
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    sine_affine, modePower, h4]
  simp_rw [h3]
  rw [intervalIntegral.integral_const_mul]
  change (Real.sqrt 2 / sineRate n * sineShift z w n +
      Real.sqrt 2 * (∫ t in (0:ℝ)..1, sineWave n t * X t ω))^2 = _
  have ha : bridgeScale n = (Real.sqrt 2 / sineRate n)^2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sineRate, mul_pow]
    rfl
  rw [ha, ← mul_pow]
  congr 1
  have hn := sineRate_pos n
  field_simp
  ring

end
end Landau.Sharp
