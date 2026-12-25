module
public import Sharp.SmallProfile
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem band_cost {d : ℕ} {ν : Curve d} {t δ a : ℝ}
    (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hm : MinDiffusion (ν 0) δ) (ha : 0 < a)
    (hf : a * scale t ≤ bandClock d δ t) :
    sliceCost ν n t ≤ heatRatio d t *
      ((3+1/(2*order d))*scale t/a - 5/2*scale t^2) := by
  have hd := hv.dim
  have hq := order_pos hd
  have hp := thermalFactor_pos d t
  have hs := (scale_range ht).1
  let y := ((d:ℝ)/order d)*(thermalFactor d t * Real.exp (2*t)^2)
  have hy : 0 ≤ y := by unfold y; positivity
  obtain ⟨hT,htr,hi,_⟩ := physical_signed_source hd hv ht.le n hr
  have hc := cold_trace hd hT htr hp.le (thermal_strict hd ht) hi
  have hK : 0 ≤ y * scale t^2 := by positivity
  have hh : ∀ i, y*scale t^2 * info (flowLog ν (regR n) (regS n) t) i ≤
      y*scale t/a := by
    intro i
    have hclock := physical_clock hv ht.le hm (rescaling_reg n) i
    have hinfo : 0 ≤ info (flowLog ν (regR n) (regS n) t) i := energy_nonneg _ _
    have hprod : a*scale t*info (flowLog ν (regR n) (regS n) t) i ≤ 1 := by
      calc
        a*scale t*info (flowLog ν (regR n) (regS n) t) i ≤
            bandClock d δ t*info (flowLog ν (regR n) (regS n) t) i :=
          mul_le_mul_of_nonneg_right hf hinfo
        _ ≤ 1 := hclock
    have hB : 0 ≤ y*scale t/a := by positivity
    have hfact : y*scale t^2*info (flowLog ν (regR n) (regS n) t) i =
        (y*scale t/a)*(a*scale t*info (flowLog ν (regR n) (regS n) t) i) := by
      field_simp
    rw [hfact]
    exact mul_le_of_le_one_right hB hprod
  apply le_of_mul_le_mul_left _ hq
  apply (signed_load hv ht n hr).trans
  apply (cold_cost hd hT htr hc hK hh).trans
  have he : 3*(d:ℝ)-5/2 = order d*(3+1/(2*order d)) := by
    field_simp
    unfold order
    ring
  rw [he]
  unfold y heatRatio
  exact le_of_eq (by ring)

#print axioms band_cost
end
end Landau.Sharp
