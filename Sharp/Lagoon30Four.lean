module
public import Sharp.Lagoon30Rate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Lagoon
variable {d : ℕ}

variable {j t : ℝ} {E F : ℝ → ℝ}

namespace System
variable (h : System j E F) (hj : j ∈ Icc (0:ℝ) (1/3)) (ht : t ∈ Ioc (0:ℝ) (103/1000))

include h hj ht

theorem errors {X Y U V : ℝ}
    (hx : E t = t*X) (hy : F t = t^2*Y)
    (hu : deriv E t = X+t*U) (hv : deriv F t = 2*t*Y+t^2*V) :
    |X| ≤ 3/100000 ∧ |U| ≤ 8/10000 ∧ |Y| ≤ 7/100000 ∧ |V| ≤ 22/10000 := by
  have ht0 := ht.1
  have he := h.valueE hj ht
  have hf := h.valueF hj ht
  have he' := h.rateE hj ht
  have hf' := h.rateF hj ht
  rw [hx,abs_mul,abs_of_pos ht0] at he
  rw [hy,abs_mul,abs_of_pos (by positivity : 0 < t^2)] at hf
  have hX : |X| ≤ 1/80*t^3 := by
    apply (mul_le_mul_iff_right₀ ht0).mp
    linarith only [he]
  have hY : |Y| ≤ 1/40*t^3 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < t^2)).mp
    linarith only [hf]
  have hU : |U| ≤ 1/16*t^2 := by
    apply (mul_le_mul_iff_right₀ ht0).mp
    have hm : |t*U| ≤ |deriv E t|+|X| := by
      simpa only [hu,add_sub_cancel_left] using (abs_sub (deriv E t) X)
    rw [abs_mul,abs_of_pos ht0] at hm
    linarith only [hm,he',hX]
  have hV : |V| ≤ 9/50*t^2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < t^2)).mp
    have hm : |t^2*V| ≤ |deriv F t|+|2*t*Y| := by
      simpa only [hv,add_sub_cancel_left] using (abs_sub (deriv F t) (2*t*Y))
    rw [abs_mul,abs_of_pos (by positivity : 0 < t^2),abs_mul (2*t),
      abs_of_pos (by positivity : 0 < 2*t)] at hm
    linarith only [hm,hf',mul_le_mul_of_nonneg_left hY ht0.le]
  have h2 := pow_le_pow_left₀ ht0.le ht.2 2
  have h3 := pow_le_pow_left₀ ht0.le ht.2 3
  exact ⟨by linarith only [hX,h3],by linarith only [hU,h2],
    by linarith only [hY,h3],by linarith only [hV,h2]⟩

#print axioms errors

end System

end Lagoon
end
end Landau.Sharp
