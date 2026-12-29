module
public import Sharp.Intrinsic29Differential
public import Sharp.Intrinsic29Angle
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
theorem angle_cont : ContinuousAt (fun z => angle d (X z) (R z) (U z)) p :=
  (hu.continuousAt.mul (diff_width d hx ha.width.2).continuousAt.sqrt).mul
    (diff_pace hd hx hr (hu.pow 2) ha).continuousAt.sqrt

variable (hp : 0 < X p)
include hp

theorem diff_angle : ContDiffAt ℝ 1 (fun z => angle d (X z) (R z) (U z)) p :=
  (hu.mul ((diff_width d hx ha.width.2).sqrt (width_pos hd ⟨hp,ha.width.2⟩).ne')).mul
    ((diff_pace hd hx hr (hu.pow 2) ha).sqrt (pace_pos hd ha).ne')

theorem diff_outHot : ContDiffAt ℝ 1 (fun z => outHot d (X z) (R z) (U z)) p :=
  (((diff_lapse hd hx hr (hu.pow 2) ha).add (contDiffAt_const.mul
    (diff_instant hd hx hr ha.width ha.base))).exp.mul
      ((diff_pace hd hx hr (hu.pow 2) ha).sqrt (pace_pos hd ha).ne')).mul
        (diff_sinc (diff_angle hd hx hr hu ha hp))

theorem diff_outCold : ContDiffAt ℝ 1 (fun z => outCold d (X z) (R z) (U z)) p :=
  (((contDiffAt_const.mul (diff_lapse hd hx hr (hu.pow 2) ha)).sub
    (contDiffAt_const.mul (diff_instant hd hx hr ha.width ha.base))).exp.mul
      ((diff_pace hd hx hr (hu.pow 2) ha).sqrt (pace_pos hd ha).ne')).mul
        (diff_sinc (diff_angle hd hx hr hu ha hp))

theorem diff_bias : ContDiffAt ℝ 1 (fun z => bias d (X z) (R z) (U z)) p := by
  have hs := diff_sinc ((diff_angle hd hx hr hu ha hp).div_const 2)
  have hh := diff_lapse hd hx hr (hu.pow 2) ha
  exact ((diff_pace hd hx hr (hu.pow 2) ha).div_const 2).mul
    ((diff_rel hh).sub (hh.exp.mul (hs.pow 2)))

omit hp in
theorem diff_expand : ContDiffAt ℝ 1 (fun z => expand d (X z) (R z) (U z)) p :=
  (((contDiffAt_const.mul (diff_width d hx ha.width.2)).mul
    (diff_pace hd hx hr (hu.pow 2) ha)).div_const 2).mul
      (diff_rel (contDiffAt_const.mul (diff_lapse hd hx hr (hu.pow 2) ha)))

theorem diff_project : ContDiffAt ℝ 1 (fun z => project d (X z) (R z) (U z)) p :=
  ((((diff_width d hx ha.width.2).mul
    (diff_pace hd hx hr (hu.pow 2) ha)).div_const 2).neg.mul
      (contDiffAt_const.mul (diff_lapse hd hx hr (hu.pow 2) ha)).exp).mul
        ((diff_sinc ((diff_angle hd hx hr hu ha hp).div_const 2)).pow 2)

#print axioms diff_outHot
#print axioms diff_bias
#print axioms diff_project

end Intrinsic
end
end Landau.Sharp
