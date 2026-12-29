module
public import Sharp.Intrinsic29TurnDiff
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Intrinsic
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Arch (fraction time cutoff rewind gap clock_pos)
variable {G : ℕ → Grid T} {a : ℕ → ℝ} {h j θ : ℝ}
variable {l : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X R H U : E → ℝ} {p : E}
variable (hd : 4 ≤ d) (hx : ContDiffAt ℝ 1 X p)
    (hr : ContDiffAt ℝ 1 R p) (hu : ContDiffAt ℝ 1 U p)
    (ha : Valid (X p) (R p) ((U p)^2))
include hd hx hr hu ha
theorem outHot_cont : ContinuousAt (fun z => outHot d (X z) (R z) (U z)) p := by
  have hh := (diff_lapse hd hx hr (hu.pow 2) ha).continuousAt
  have hi := (diff_instant hd hx hr ha.width ha.base).continuousAt
  have hs := (diff_pace hd hx hr (hu.pow 2) ha).continuousAt.sqrt
  exact ((hh.add (continuousAt_const.mul hi)).rexp.mul hs).mul
    ((Real.continuous_sinc.continuousAt).comp (angle_cont hd hx hr hu ha))

theorem outCold_cont : ContinuousAt (fun z => outCold d (X z) (R z) (U z)) p := by
  have hh := (diff_lapse hd hx hr (hu.pow 2) ha).continuousAt
  have hi := (diff_instant hd hx hr ha.width ha.base).continuousAt
  have hs := (diff_pace hd hx hr (hu.pow 2) ha).continuousAt.sqrt
  exact (((continuousAt_const.mul hh).sub (continuousAt_const.mul hi)).rexp.mul hs).mul
    ((Real.continuous_sinc.continuousAt).comp (angle_cont hd hx hr hu ha))

theorem bias_cont : ContinuousAt (fun z => bias d (X z) (R z) (U z)) p := by
  have hs := Real.continuous_sinc.continuousAt.comp
    ((angle_cont hd hx hr hu ha).div_const 2)
  have hh := diff_lapse hd hx hr (hu.pow 2) ha
  exact ((diff_pace hd hx hr (hu.pow 2) ha).continuousAt.div_const 2).mul
    ((diff_rel hh).continuousAt.sub (hh.continuousAt.rexp.mul (hs.pow 2)))

theorem project_cont : ContinuousAt (fun z => project d (X z) (R z) (U z)) p := by
  have hs := Real.continuous_sinc.continuousAt.comp
    ((angle_cont hd hx hr hu ha).div_const 2)
  have hp := (diff_pace hd hx hr (hu.pow 2) ha).continuousAt
  have hw := (diff_width d hx ha.width.2).continuousAt
  have hh := (diff_lapse hd hx hr (hu.pow 2) ha).continuousAt
  exact (((hw.mul hp).div_const 2).neg.mul (continuousAt_const.mul hh).rexp).mul (hs.pow 2)

#print axioms outHot_cont
#print axioms project_cont

end Intrinsic
end
end Landau.Sharp
