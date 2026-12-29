module
public import Sharp.Intrinsic29Lapse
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
theorem diff_rel (hx : ContDiffAt ℝ 1 X p) :
    ContDiffAt ℝ 1 (fun z => exprel (X z)) p :=
  (exprel_analytic _).contDiffAt.comp p hx

theorem diff_rel₂ (hx : ContDiffAt ℝ 1 X p) :
    ContDiffAt ℝ 1 (fun z => exprel₂ (X z)) p :=
  (exprel₂_analytic _).contDiffAt.comp p hx

theorem diff_log (hx : ContDiffAt ℝ 1 X p) (h : X p < 1) :
    ContDiffAt ℝ 1 (fun z => logrel (X z)) p :=
  (logrel_analytic h).contDiffAt.comp p hx

theorem diff_sinc (hx : ContDiffAt ℝ 1 X p) :
    ContDiffAt ℝ 1 (fun z => Real.sinc (X z)) p :=
  (sinc_analytic _).contDiffAt.comp p hx

theorem diff_time (hx : ContDiffAt ℝ 1 X p) (h : X p < 1) :
    ContDiffAt ℝ 1 (fun z => time (X z)) p :=
  ((contDiffAt_const.sub hx).log (sub_pos.mpr h).ne').neg.div_const _

theorem diff_width (d : ℕ) (hx : ContDiffAt ℝ 1 X p) (h : X p < 1) :
    ContDiffAt ℝ 1 (fun z => width d (X z)) p := by
  have ht := diff_time hx h
  simp only [width,clock,damp]
  fun_prop

theorem diff_dist (d : ℕ) (hx : ContDiffAt ℝ 1 X p)
    (hr : ContDiffAt ℝ 1 R p) (h : X p < 1) :
    ContDiffAt ℝ 1 (fun z => distance d (X z) (R z)) p :=
  contDiffAt_const.mul (hr.mul (diff_width d hx h))

theorem diff_speed (hd : 4 ≤ d) (hx : ContDiffAt ℝ 1 X p)
    (hr : ContDiffAt ℝ 1 R p) (hξ : X p ∈ Ico (0:ℝ) 1) (ha : R p ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (fun z => speed d (X z) (R z)) p :=
  (contDiffAt_const.sub (diff_dist d hx hr hξ.2)).inv
    (sub_pos.mpr (distance_mem hd hξ ha).2).ne'

theorem diff_offset (hd : 4 ≤ d) (hx : ContDiffAt ℝ 1 X p)
    (hr : ContDiffAt ℝ 1 R p) (hξ : X p ∈ Ico (0:ℝ) 1) (ha : R p ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (fun z => offset d (X z) (R z)) p :=
  hr.mul (diff_log (diff_dist d hx hr hξ.2) (distance_mem hd hξ ha).2)

theorem diff_instant (hd : 4 ≤ d) (hx : ContDiffAt ℝ 1 X p)
    (hr : ContDiffAt ℝ 1 R p) (hξ : X p ∈ Ico (0:ℝ) 1) (ha : R p ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (fun z => instant d (X z) (R z)) p :=
  ((contDiffAt_const.sub (diff_dist d hx hr hξ.2)).log
    (sub_pos.mpr (distance_mem hd hξ ha).2).ne').neg.div_const _

theorem diff_lapse (hd : 4 ≤ d) (hx : ContDiffAt ℝ 1 X p)
    (hr : ContDiffAt ℝ 1 R p) (hh : ContDiffAt ℝ 1 H p) (ha : Valid (X p) (R p) (H p)) :
    ContDiffAt ℝ 1 (fun z => lapse d (X z) (R z) (H z)) p :=
  (diff_instant hd hx (hr.add hh) ha.width ha.last).sub
    (diff_instant hd hx hr ha.width ha.base)

theorem diff_pace (hd : 4 ≤ d) (hx : ContDiffAt ℝ 1 X p)
    (hr : ContDiffAt ℝ 1 R p) (hh : ContDiffAt ℝ 1 H p) (ha : Valid (X p) (R p) (H p)) :
    ContDiffAt ℝ 1 (fun z => pace d (X z) (R z) (H z)) p := by
  have hs := diff_speed hd hx hr ha.width ha.base
  exact hs.mul (diff_log ((diff_dist d hx hh ha.width.2).mul hs) (jump_mem hd ha).2)

#print axioms diff_lapse
#print axioms diff_pace

end Intrinsic
end
end Landau.Sharp
