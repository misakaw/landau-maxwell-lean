module
public import Sharp.Lagoon30Range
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

theorem rateE : |deriv E t| ≤ 1/20*t^3 := by
  have ht0 := ht.1
  have hb := base hj ht
  have hu : 897/1000*|deriv E t| ≤ 1/24*t^3+1/80*t^4 := by
    calc
      _ ≤ weight j t * |deriv E t| :=
        mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = |weight j t*deriv E t + E t - E t| := by
        rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (show 0 ≤ weight j t by linarith only [hb])]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (h.forceE hj ht) (h.valueE hj ht))
  linarith only [hu,mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ t^3 by positivity),
    show 0 ≤ t^3 by positivity]

theorem rateF : |deriv F t| ≤ 13/100*t^4 := by
  have hb := base hj ht
  have hj0 := hj.1
  have hf : |2*(1+j)*F t| ≤ 8/3*(1/40*t^5) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(1+j))]
    exact mul_le_mul (by linarith only [hj.2]) (h.valueF hj ht) (abs_nonneg _) (by norm_num)
  have hu : 897/1000*|deriv F t| ≤ 13/120*t^4+8/3*(1/40*t^5) := by
    calc
      _ ≤ weight j t * |deriv F t| :=
        mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = |weight j t*deriv F t + 2*(1+j)*F t - 2*(1+j)*F t| := by
        rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (show 0 ≤ weight j t by linarith only [hb])]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (h.forceF hj ht) hf)
  linarith only [hu,mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ t^4 by positivity),
    show 0 ≤ t^4 by positivity]

#print axioms rateE
#print axioms rateF

end System

end Lagoon
end
end Landau.Sharp
