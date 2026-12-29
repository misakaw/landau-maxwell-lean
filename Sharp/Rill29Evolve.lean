module
public import Sharp.Rill29Values
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rill
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (clock damp cap)
open Arch (rewind cutoff time)
open Intrinsic (width instant speed distance baseVar entries variation)
variable {ξ r S l : ℝ}

variable (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1)
  (hr : r ∈ Icc (0:ℝ) 1)

theorem dclock_mul (S r : ℝ) : HasDerivAt (fun u => u*S) S r := by
  simpa only [one_mul] using (hasDerivAt_id' r).mul_const S

include hd hξ hr

theorem speed_time :
    HasDerivAt (speed d ξ) ((1-beta d)*Intrinsic.width d ξ*(speed d ξ r)^2) r := by
  have hv : 0 < cutoff d (r*Intrinsic.width d ξ) := valid hd hξ hr
  convert (dβ hv).comp r (dclock_mul (Intrinsic.width d ξ) r) using 1
  · rfl
  rw [speed_eq]
  ring

include hl

theorem hot_time :
    HasDerivAt (hot d l ξ)
      (riseHot d l ξ r + Intrinsic.width d ξ * speed d ξ r * hot d l ξ r) r := by
  have hc : 0 < cutoff d (r*Intrinsic.width d ξ) := valid hd hξ hr
  have hv := Intrinsic.baseVar_pos hd hl (Ioo_subset_Ico_self hξ)
  have hs := Intrinsic.width_pos hd hξ
  have hh := ((dG hd hc).sub ((dR hd hc).const_mul (A l ξ))).comp r (dclock_mul (Intrinsic.width d ξ) r)
  convert hh.div_const (baseVar d l ξ*(Intrinsic.width d ξ)^2) using 1
  · rfl
  simp only [riseHot,hot,speed_eq]
  field_simp
  ring

theorem cold_time :
    HasDerivAt (cold d l ξ)
      (riseCold d l ξ r + beta d * Intrinsic.width d ξ * speed d ξ r * cold d l ξ r) r := by
  have hc : 0 < cutoff d (r*Intrinsic.width d ξ) := valid hd hξ hr
  have hv := Intrinsic.baseVar_pos hd hl (Ioo_subset_Ico_self hξ)
  have hs := Intrinsic.width_pos hd hξ
  have hh := ((dcut d (r*Intrinsic.width d ξ)).mul
    ((dG hd hc).add ((dR hd hc).const_mul (beta d*A l ξ)))).comp r (dclock_mul (Intrinsic.width d ξ) r)
  convert hh.div_const (baseVar d l ξ*Intrinsic.width d ξ) using 1
  · rfl
  simp only [riseCold,cold,speed_eq,Pi.add_apply,β]
  field_simp
  ring

#print axioms hot_time
#print axioms cold_time

end Rill
end
end Landau.Sharp
