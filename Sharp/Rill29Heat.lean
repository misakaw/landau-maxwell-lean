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

theorem ysq (d : ℕ) (ξ r : ℝ) :
    (Y d (r*Intrinsic.width d ξ))^2 = Real.exp (4*instant d ξ r) := by
  rw [Y,sq,← Real.exp_add]
  unfold instant
  congr 1
  ring

theorem thermal (d : ℕ) (ξ r : ℝ) :
    (Y d (r*Intrinsic.width d ξ))^2 * Real.exp (-4*(1+beta d)*instant d ξ r) =
    W d (r*Intrinsic.width d ξ) := by
  rw [ysq,← Real.exp_add,W]
  unfold instant
  congr 1
  ring

include hd hξ hr
theorem thermal_cold :
    Real.exp (2*(1+beta d)*instant d ξ r) * speed d ξ r =
      (Y d (r*Intrinsic.width d ξ))^2 := by
  rw [Intrinsic.speed_exp hd (Ioo_subset_Ico_self hξ) hr,← Real.exp_add,ysq]
  congr 1
  ring

theorem cold_exact (l : ℝ) :
    entries d l ξ r 0 .coldHeat = riseCold d l ξ r := by
  change Intrinsic.coldHeat d l ξ r ((0:ℝ)^2) = _
  simp only [Intrinsic.coldHeat,zero_pow (by decide : 2 ≠ 0),add_zero,Intrinsic.pace_at,
    Intrinsic.coldBase_at,thermal_cold hd hξ hr,Intrinsic.sourceCold,
    riseCold,A,← thermal]
  ring

include hl
theorem hot_exact :
    entries d l ξ r 0 .hotHeat = riseHot d l ξ r := by
  have hv := Intrinsic.baseVar_pos hd hl (Ioo_subset_Ico_self hξ)
  have hs := Intrinsic.width_pos hd hξ
  change Intrinsic.hotHeat d l ξ r ((0:ℝ)^2) = _
  simp only [Intrinsic.hotHeat,zero_pow (by decide : 2 ≠ 0),add_zero,Intrinsic.pace_at,
    Intrinsic.heatBase_at hd hξ hr,Intrinsic.sourceHot,riseHot,A,← thermal,ysq,speed_eq]
  field_simp

#print axioms cold_exact
#print axioms hot_exact

end Rill
end
end Landau.Sharp
