module
public import Sharp.ExtremeCost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem extreme_factor {d : ℕ} {t A : ℝ} {ν : Curve d} (hv : MomentFlow ν) (ht : 0 < t)
    (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t))
    (ha : heatRatio d t * scale t^2 * ((3+1/(2*order d))*(1-thermalFactor d t)
       -5/2*fisherClock d t) ≤ A*fisherClock d t*(1-thermalFactor d t)) :
    sliceCost ν n t ≤ A := by
  have hq := order_pos hv.dim
  have hr' := sub_pos.mpr (thermal_strict hv.dim ht)
  have hh : 0 < fisherClock d t :=
    (mul_pos (heatRatio_pos hv.dim _) (sq_pos_of_pos (scale_range ht).1)).trans_le
      (damped_clock hv.dim ht.le)
  apply (extreme_cost hv ht n hr).trans
  apply le_of_mul_le_mul_right _ hr'
  apply le_of_mul_le_mul_right _ hh
  rw [mul_right_comm A _ (fisherClock d t)]
  apply le_trans _ ha
  exact le_of_eq (by field_simp)

theorem small_thermal {d : ℕ} {p : ℕ} (he : relaxationRate d = (p:ℝ)*2) (t : ℝ) :
    thermalFactor d t = (1-scale t)^p := by
  rw [scale,sub_sub_cancel,thermalFactor,← Real.exp_natCast_mul,he]
  congr 1
  ring

end
end Landau.Sharp
