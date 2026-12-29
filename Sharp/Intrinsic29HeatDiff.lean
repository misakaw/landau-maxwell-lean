module
public import Sharp.Intrinsic29Heat
public import Sharp.Intrinsic29Variance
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
    (hr : ContDiffAt ℝ 1 R p) (hh : ContDiffAt ℝ 1 H p)
    (ha : Valid (X p) (R p) (H p))
include hd hx hr hh ha
theorem diff_heatBase (l : ℝ) :
    ContDiffAt ℝ 1 (fun z => heatBase d l (X z) (R z) (H z)) p :=
  diff_part _ _ (diff_ratio hd hx ha.width) (diff_instant hd hx hr ha.width ha.base)
    (diff_lapse hd hx hr hh ha) (hh.mul (diff_pace hd hx hr hh ha))
    (diff_offset hd hx hr ha.width ha.base)

theorem diff_coldBase (l : ℝ) :
    ContDiffAt ℝ 1 (fun z => coldBase d l (X z) (R z) (H z)) p := by
  have hu := diff_instant hd hx hr ha.width ha.base
  have ht := diff_lapse hd hx hr hh ha
  exact (diff_rel (contDiffAt_const.mul ht)).add
    ((contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul hx))).mul
      (diff_kick _ hu ht))

theorem diff_hotHeat (hl : l ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (fun z => hotHeat d l (X z) (R z) (H z)) p := by
  have ht := diff_instant hd hx (hr.add hh) ha.width ha.last
  have he : ContDiffAt ℝ 1 (fun z => 4*instant d (X z) (R z+H z)) p := contDiffAt_const.mul ht
  exact ((he.exp.mul (diff_pace hd hx hr hh ha)).mul
    (diff_heatBase hd hx hr hh ha l)).div (diff_var hd hx ha.width l)
      (baseVar_pos hd hl ha.width).ne'

theorem diff_coldHeat (hl : l ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (fun z => coldHeat d l (X z) (R z) (H z)) p := by
  have ht := diff_instant hd hx (hr.add hh) ha.width ha.last
  have he : ContDiffAt ℝ 1 (fun z => 2*(1+beta d)*instant d (X z) (R z+H z)) p :=
    contDiffAt_const.mul ht
  exact ((he.exp.mul (diff_pace hd hx hr hh ha)).mul
    (diff_coldBase hd hx hr hh ha l)).div (diff_var hd hx ha.width l)
      (baseVar_pos hd hl ha.width).ne'

#print axioms diff_hotHeat
#print axioms diff_coldHeat

end Intrinsic
end
end Landau.Sharp
