module
public import Sharp.ColdSlice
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



def heatRatio (d : ℕ) (t : ℝ) := ((d:ℝ)/order d)*(thermalFactor d t * Real.exp (2*t)^2)

theorem exact_cold_slice (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t)) {a : ℝ} (ha : 0 < a)
    (hf : fisherClock d t = a * scale t^2) :
    sliceCost ν n t ≤ heatRatio d t * ((3+1/(2*order d))/a - 5/2*scale t^2) := by
  have hd := hv.dim
  have hq := order_pos hd
  have hp := thermalFactor_pos d t
  let y := ((d:ℝ)/order d)*(thermalFactor d t * Real.exp (2*t)^2)
  have hy : 0 ≤ y := by unfold y;positivity
  obtain ⟨hT,htr,hi,_⟩ := physical_signed_source hd hv ht.le n hr
  have hc := cold_trace hd hT htr hp.le (thermal_strict hd ht) hi
  have hk : 0 ≤ y*scale t^2 := by positivity
  have hh : ∀ i, y*scale t^2 * info (flowLog ν (regR n) (regS n) t) i ≤ y/a := by
    intro i
    have h := physical_clock hv ht.le (min_zero hv) (rescaling_reg n) i
    rw [bandClock,sub_zero,one_mul,zero_mul,add_zero,hf] at h
    rw [le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left h hy]
  apply le_of_mul_le_mul_left _ hq
  apply (signed_load hv ht n hr).trans
  apply (cold_cost hd hT htr hc hk hh).trans
  have he : 3*(d:ℝ)-5/2 = order d*(3+1/(2*order d)) := by
    field_simp
    unfold order
    ring
  rw [he]
  unfold y heatRatio
  exact le_of_eq (by ring)

#print axioms exact_cold_slice

end
end Landau.Sharp
