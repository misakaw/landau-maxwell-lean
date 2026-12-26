module
public import Sharp.ProcessIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def sineAntideriv (a z w t : ℝ) :=
  w * Real.sin (a*t)/a^2 - (z+t*w)*Real.cos (a*t)/a

theorem affine_sin_integral {a : ℝ} (ha : a ≠ 0) (z w x y : ℝ) :
    (∫ t in x..y, Real.sin (a*t) * (z+t*w)) =
      sineAntideriv a z w y - sineAntideriv a z w x := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (by
    exact (show Continuous (fun t => Real.sin (a*t)*(z+t*w)) by fun_prop).intervalIntegrable _ _)
  intro t _
  have ht : HasDerivAt (fun x => a*x) a t := by simpa using (hasDerivAt_id' t).const_mul a
  have hl : HasDerivAt (fun x => z+x*w) w t := by
    simpa using ((hasDerivAt_id' t).mul_const w).const_add z
  convert ((ht.sin.const_mul w).div_const (a^2)).sub ((hl.mul ht.cos).div_const a) using 1
  · rfl
  field_simp
  ring

def pinKernel (s t : ℝ) := min s t - s*t

theorem kernel_sin {a : ℝ} (ha : a ≠ 0) (hz : Real.sin a = 0) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, Real.sin (a*t) * pinKernel s t) = Real.sin (a*s) / a^2 := by
  have hc : Continuous (fun t => Real.sin (a*t) * pinKernel s t) := by
    unfold pinKernel
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s 1)]
  have hl : (∫ t in (0:ℝ)..s, Real.sin (a*t)*pinKernel s t) =
      ∫ t in (0:ℝ)..s, Real.sin (a*t)*(0+t*(1-s)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro t ht
    dsimp [pinKernel]
    rw [min_eq_right ht.2]
    ring
  have hr : (∫ t in s..1, Real.sin (a*t)*pinKernel s t) =
      ∫ t in s..1, Real.sin (a*t)*(s+t*(-s)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.2]
    intro t ht
    dsimp [pinKernel]
    rw [min_eq_left ht.1]
    ring
  rw [hl, hr, affine_sin_integral ha, affine_sin_integral ha]
  simp only [sineAntideriv, mul_zero, Real.sin_zero, mul_one, hz]
  ring

end
end Landau.Sharp
