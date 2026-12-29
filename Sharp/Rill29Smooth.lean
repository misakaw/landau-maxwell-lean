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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {f g : E → ℝ}

theorem diffTime (hf : ContDiffAt ℝ 2 f p) (hp : f p < 1) :
    ContDiffAt ℝ 2 (fun z => time (f z)) p :=
  (((contDiffAt_const.sub hf).log (sub_pos.mpr hp).ne').neg).div_const _

theorem diffWidth (d : ℕ) (hf : ContDiffAt ℝ 2 f p) (hp : f p < 1) :
    ContDiffAt ℝ 2 (fun z => Intrinsic.width d (f z)) p :=
  (contDiffAt_const.sub (contDiffAt_const.mul (diffTime hf hp)).exp).div_const _

theorem diffCut (d : ℕ) (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 2 (fun z => cutoff d (f z)) p :=
  contDiffAt_const.sub (contDiffAt_const.mul hf)

theorem diffSpeed (hf : ContDiffAt ℝ 2 f p) (hp : 0 < cutoff d (f p)) :
    ContDiffAt ℝ 2 (fun z => β d (f z)) p :=
  (diffCut d hf).inv hp.ne'

theorem diffRewind (hf : ContDiffAt ℝ 2 f p) (hp : 0 < cutoff d (f p)) :
    ContDiffAt ℝ 2 (fun z => rewind d (f z)) p :=
  (((diffCut d hf).log hp.ne').neg).div_const _

theorem diffY (hf : ContDiffAt ℝ 2 f p) (hp : 0 < cutoff d (f p)) :
    ContDiffAt ℝ 2 (fun z => Y d (f z)) p :=
  (contDiffAt_const.mul (diffRewind hf hp)).exp

theorem diffW (hf : ContDiffAt ℝ 2 f p) (hp : 0 < cutoff d (f p)) :
    ContDiffAt ℝ 2 (fun z => W d (f z)) p :=
  (contDiffAt_const.mul (diffRewind hf hp)).exp

theorem diffG (hf : ContDiffAt ℝ 2 f p) (hp : 0 < cutoff d (f p)) :
    ContDiffAt ℝ 2 (fun z => G d (f z)) p :=
  ((diffY hf hp).pow 2).sub (diffY hf hp)

theorem diffR (hf : ContDiffAt ℝ 2 f p) (hp : 0 < cutoff d (f p)) :
    ContDiffAt ℝ 2 (fun z => R d (f z)) p :=
  ((diffY hf hp).sub (diffW hf hp)).div_const _

theorem diffA (l : ℝ) (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 2 (fun z => A l (f z)) p :=
  contDiffAt_const.sub (contDiffAt_const.mul hf)

#print axioms diffR

end Rill
end
end Landau.Sharp
