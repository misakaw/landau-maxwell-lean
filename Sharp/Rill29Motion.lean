module
public import Sharp.Rill29Frame
public import Sharp.Rill29Heat
public import Sharp.Rill29Evolve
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

open Sill (Frame Data Ties Aligned Moves Prepared)


include hd hξ hr
theorem dSpeed_time :
    HasDerivAt (dotX (speed d) ξ) ((frame d l ξ r).du (beta d)) r := by
  apply mixed (regular_speed hd hξ hr)
    (g:=fun u => (1-beta d)*Intrinsic.width d u*(speed d u r)^2)
  · filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with u hu
    exact speed_time hd hu hr
  have h := ((width_dot hξ d).const_mul (1-beta d)).mul ((speed_dot hd hξ hr).pow 2)
  convert h using 1
  norm_num [frame,Frame.du,Pi.pow_apply]
  ring

include hl
theorem hot_drift :
    HasDerivAt (hot d l ξ) ((frame d l ξ r).dm (entries d l ξ r 0)) r := by
  unfold Frame.dm
  rw [hot_exact hd hl hξ hr]
  exact hot_time hd hl hξ hr

theorem cold_drift :
    HasDerivAt (cold d l ξ) ((frame d l ξ r).db (beta d) (entries d l ξ r 0)) r := by
  unfold Frame.db
  rw [cold_exact hd hξ hr l]
  exact cold_time hd hl hξ hr

theorem dHot_time :
    HasDerivAt (dotX (hot d l) ξ) ((frame d l ξ r).dh (variation d l ξ r 0)) r := by
  apply mixed (regular_hot hd hl hξ hr)
    (g:=fun u => (frame d l u r).dm (entries d l u r 0))
  · filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with u hu
    exact hot_drift hd hl hu hr
  have hv := Intrinsic.entries_deriv hd hl
    (Intrinsic.zero_valid (Ioo_subset_Ico_self hξ) hr) hξ.1 .hotHeat
  have h := hv.add (((width_dot hξ d).mul (speed_dot hd hξ hr)).mul (hot_dot hd hl hξ hr))
  convert h using 1
  · rfl
  simp only [Frame.dh,frame,Pi.mul_apply]
  ring

theorem dCold_time :
    HasDerivAt (dotX (cold d l) ξ) ((frame d l ξ r).dl (beta d) (variation d l ξ r 0)) r := by
  apply mixed (regular_cold hd hl hξ hr)
    (g:=fun u => (frame d l u r).db (beta d) (entries d l u r 0))
  · filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with u hu
    exact cold_drift hd hl hu hr
  have hv := Intrinsic.entries_deriv hd hl
    (Intrinsic.zero_valid (Ioo_subset_Ico_self hξ) hr) hξ.1 .coldHeat
  have h := hv.add ((((width_dot hξ d).const_mul (beta d)).mul (speed_dot hd hξ hr)).mul (cold_dot hd hl hξ hr))
  convert h using 1
  · rfl
  simp only [Frame.dl,frame,Pi.mul_apply]
  ring

theorem motion :
    Moves (frame d l ξ) r (beta d) (entries d l ξ r 0) (variation d l ξ r 0) :=
  ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,speed_time hd hξ hr,dSpeed_time hd hξ hr,
    hasDerivAt_const _ _,hasDerivAt_const _ _,hot_drift hd hl hξ hr,dHot_time hd hl hξ hr,
    cold_drift hd hl hξ hr,dCold_time hd hl hξ hr⟩

#print axioms motion

end Rill
end
end Landau.Sharp
