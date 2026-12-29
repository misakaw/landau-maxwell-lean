module
public import Sharp.Rill29Calibrate
public import Sharp.Rill29Smooth
public import Sharp.Rill29Mixed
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {f g : E → ℝ}

theorem diffBase (hd : 4 ≤ d) (l : ℝ) (hf : ContDiffAt ℝ 2 f p)
    (hξ : f p ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ 2 (fun z => baseVar d l (f z)) p := by
  have hw := diffWidth d hf hξ.2
  have hp : 0 < cutoff d (Intrinsic.width d (f p)) := by
    rw [Intrinsic.width,Arch.cutoff_clock hd]
    exact Vista.damp_pos _ _
  have hA := diffA l hf
  have hc := ((diffCut d hw).mul ((diffG hw hp).add
    (((contDiffAt_const (c:=beta d)).mul hA).mul (diffR hw hp)))).div hw
      (Intrinsic.width_pos hd hξ).ne'
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt (Ioo_mem_nhds hξ.1 hξ.2)] with z hz
  exact (eq_div_iff (Intrinsic.width_pos hd hz).ne').mpr (calibration hd hz l)

variable (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1)
include hd hξ

omit hd in
theorem regular_param (d : ℕ) (r : ℝ) :
    ContDiffAt ℝ 2 (fun z : Plane => z.2*Intrinsic.width d z.1) (ξ,r) := by
  exact (contDiffAt_snd).mul (diffWidth d (f:=Prod.fst) contDiffAt_fst hξ.2)

include hr
theorem regular_speed :
    ContDiffAt ℝ 2 (sheet (speed d)) (ξ,r) :=
  diffSpeed (regular_param hξ d r) (valid hd hξ hr)

include hl

theorem regular_hot :
    ContDiffAt ℝ 2 (sheet (hot d l)) (ξ,r) := by
  have hx : ContDiffAt ℝ 2 (fun z : Plane => z.1) (ξ,r) := contDiffAt_fst
  have hw := diffWidth d hx hξ.2
  have hu := regular_param hξ d r
  have hp : 0 < cutoff d (r*Intrinsic.width d ξ) := valid hd hξ hr
  have hv := diffBase hd l hx hξ
  have hn := Intrinsic.baseVar_pos hd hl (Ioo_subset_Ico_self hξ)
  have hs := Intrinsic.width_pos hd hξ
  exact ((diffG hu hp).sub ((diffA l hx).mul (diffR hu hp))).div (hv.mul (hw.pow 2))
    (mul_pos hn (pow_pos hs 2)).ne'

theorem regular_cold :
    ContDiffAt ℝ 2 (sheet (cold d l)) (ξ,r) := by
  have hx : ContDiffAt ℝ 2 (fun z : Plane => z.1) (ξ,r) := contDiffAt_fst
  have hw := diffWidth d hx hξ.2
  have hu := regular_param hξ d r
  have hp : 0 < cutoff d (r*Intrinsic.width d ξ) := valid hd hξ hr
  have hv := diffBase hd l hx hξ
  have hn := Intrinsic.baseVar_pos hd hl (Ioo_subset_Ico_self hξ)
  have hs := Intrinsic.width_pos hd hξ
  exact ((diffCut d hu).mul ((diffG hu hp).add
    ((contDiffAt_const.mul (diffA l hx)).mul (diffR hu hp)))).div (hv.mul hw) (mul_pos hn hs).ne'

#print axioms regular_hot
#print axioms regular_cold

end Rill
end
end Landau.Sharp
