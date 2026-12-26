module
public import Sharp.GreenIntegral
public import Mathlib.NumberTheory.ZetaValues
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem scale_sum : HasSum bridgeScale (1/3) := by
  have h := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).mul_left (2 / Real.pi^2)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    div_zero, sub_zero] at h
  convert h using 1
  · funext n
    unfold bridgeScale
    push_cast
    field_simp
  · field_simp
    norm_num

theorem even_scale_sum : HasSum evenScales (1/12) := by
  have he : HasSum (fun k => evenScales (2*k)) 0 := by
    convert (show HasSum (fun _ : ℕ => (0:ℝ)) 0 from hasSum_zero) using 1
    funext n
    simp [evenScales]
  have ho : HasSum (fun k => evenScales (2*k+1)) (1/12) := by
    convert scale_sum.div_const 4 using 1
    · funext n
      have hv : Even (2*n+1+1) := ⟨n+1,by omega⟩
      rw [evenScales, ite_eq_left hv]
      unfold bridgeScale
      push_cast
      rw [show (2:ℝ)*n+1+1 = 2*(n+1) by ring, mul_pow]
      field_simp
      ring
    · norm_num
  simpa only [zero_add] using HasSum.even_add_odd (f := evenScales) he ho

theorem odd_scale_sum : HasSum oddScales (1/4) := by
  convert scale_sum.sub even_scale_sum using 1
  · funext n
    unfold oddScales evenScales
    rcases Nat.even_or_odd (n+1) with h|h
    · simp [h,Nat.not_odd_iff_even.mpr h]
    · simp [h,Nat.not_even_iff_odd.mpr h]
  · norm_num

def sineShift (z w : ℝ) (n : ℕ) := if Odd (n+1) then 2*z+w else -w

/-- The trace accounted for by the sine modes equals the full integrated
pointwise second moment of the shifted bridge. -/
theorem bridge_trace (z w : ℝ) :
    HasSum (fun n => bridgeScale n * (1 + sineShift z w n ^ 2))
      (z^2 + z*w + w^2/3 + 1/3) := by
  convert (scale_sum.add (odd_scale_sum.mul_right ((2*z+w)^2))).add
    (even_scale_sum.mul_right (w^2)) using 1
  · funext n
    unfold sineShift oddScales evenScales
    rcases Nat.even_or_odd (n+1) with h|h
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr h), ite_eq_right (Nat.not_odd_iff_even.mpr h),
        ite_eq_left h]
      ring
    · simp only [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
      ring
  · ring


end
end Landau.Sharp
