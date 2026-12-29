module
public import Sharp.Rill29Joint
public import Sharp.Rill29Profile
public import Sharp.Sill29Recovery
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

def frame (d : ℕ) (l ξ r : ℝ) : Frame where
  S := Intrinsic.width d ξ
  s := deriv (Intrinsic.width d) ξ
  B := speed d ξ r
  u := dotX (speed d) ξ r
  N := N d l ξ
  n := deriv (N d l) ξ
  m := hot d l ξ r
  h := dotX (hot d l) ξ r
  b := cold d l ξ r
  l := dotX (cold d l) ξ r

theorem frame_initial (d : ℕ) (l ξ : ℝ) :
    (frame d l ξ 0).m = 0 ∧ (frame d l ξ 0).h = 0 ∧ (frame d l ξ 0).b = 0 ∧
      (frame d l ξ 0).l = 0 := by
  simp [frame,dotX,zero_hot,zero_cold]

include hξ
theorem width_dot (d : ℕ) :
    HasDerivAt (Intrinsic.width d) (deriv (Intrinsic.width d) ξ) ξ :=
  ((diffWidth d (f:=id) contDiffAt_id hξ.2).differentiableAt (by norm_num)).hasDerivAt

include hd hl
theorem norm_dot : HasDerivAt (N d l) (deriv (N d l) ξ) ξ := by
  have hv : ContDiffAt ℝ 2 (baseVar d l) ξ :=
    diffBase hd l (f:=id) contDiffAt_id hξ
  have he : ContDiffAt ℝ 2 (A l) ξ := diffA l (f:=id) contDiffAt_id
  have nn : ContDiffAt ℝ 2 (N d l) ξ :=
    (contDiffAt_const.mul he).div hv (Intrinsic.baseVar_pos hd hl (Ioo_subset_Ico_self hξ)).ne'
  exact (nn.differentiableAt (by norm_num)).hasDerivAt

include hr
theorem hot_dot :
    HasDerivAt (fun u => hot d l u r) (dotX (hot d l) ξ r) ξ :=
  (dx ((regular_hot hd hl hξ hr).differentiableAt (by norm_num))).differentiableAt.hasDerivAt

theorem cold_dot :
    HasDerivAt (fun u => cold d l u r) (dotX (cold d l) ξ r) ξ :=
  (dx ((regular_cold hd hl hξ hr).differentiableAt (by norm_num))).differentiableAt.hasDerivAt

omit hl in
theorem speed_dot :
    HasDerivAt (fun u => speed d u r) (dotX (speed d) ξ r) ξ :=
  (dx ((regular_speed hd hξ hr).differentiableAt (by norm_num))).differentiableAt.hasDerivAt

#print axioms hot_dot
#print axioms cold_dot

end Rill
end
end Landau.Sharp
