module
public import Sharp.ColdCost
public import Sharp.ColdTrace
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem cold_slice (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t)) :
    sliceCost ν n t ≤ 3+1/(2*order d)-5/2*scale t^2 := by
  have hd := hv.dim
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq := order_pos hd
  have hp := thermalFactor_pos d t
  have ⟨hs,hs'⟩ := scale_range ht
  let y := ((d:ℝ)/order d)*(thermalFactor d t * Real.exp (2*t)^2)
  have hy : 0 ≤ y := by unfold y;positivity
  obtain ⟨hT,htr,hi,_⟩ := physical_signed_source hd hv ht.le n hr
  have hc := cold_trace hd hT htr hp.le (thermal_strict hd ht) hi
  have he : scale t^2 ≤ 1 := by nlinarith
  refine drop_scalar (y := y) hd' rfl he ?_ (sq_nonneg _)
  intro B hB
  refine (signed_load hv ht n hr).trans (cold_cost hd hT htr hc (by positivity) ?_)
  intro i
  apply le_trans _ hB
  apply le_min (damped_axes hv ht n i)
  have ha := physical_axes hv (min_zero hv) t ht n i
  rw [zero_mul,add_zero,← pow_two] at ha
  rw [mul_assoc]
  exact mul_le_of_le_one_right hy ha

#print axioms cold_slice

end
end Landau.Sharp
