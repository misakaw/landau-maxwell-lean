module
public import Sharp.BrownianPsi
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem right_slope_order {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivWithinAt g b (Ioi x) x)
    (h : ∀ y, x < y → f y - f x ≤ g y - g x) :
    a ≤ b := by
  have hn : x ∉ Ioi x := by simp
  apply le_of_tendsto_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' hn).mp hf.hasDerivWithinAt)
    ((hasDerivWithinAt_iff_tendsto_slope' hn).mp hg)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field,slope_def_field]
  exact div_le_div_of_nonneg_right (h y hy) (sub_nonneg.mpr (le_of_lt hy))

theorem log_gain_right {f : ℝ → ℝ} {x v a k : ℝ}
    (hv : 0 < v) (hf : HasDerivWithinAt f a (Ioi x) x)
    (h : ∀ y, x < y → Real.log (v+k*(y-x)) - Real.log v ≤ 2*(f y-f x)) :
    k/v ≤ 2*a := by
  have hh := (((hasDerivAt_id' x).sub_const x).const_mul k).const_add v
  have hp := hh.log (by simpa using hv.ne')
  simp only [sub_self,mul_zero,add_zero,mul_one] at hp
  apply right_slope_order hp (hf.const_mul 2)
  intro y hy
  simp only [sub_self,mul_zero,add_zero]
  linarith only [h y hy]

end
end Landau.Sharp
