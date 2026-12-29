module
public import Sharp.Intrinsic29Differential
public import Sharp.Intrinsic29Normalize
public import Sharp.Intrinsic29Increment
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
theorem diff_ratio (hd : 4 ≤ d) (hx : ContDiffAt ℝ 1 X p)
    (ha : X p ∈ Ico (0:ℝ) 1) : ContDiffAt ℝ 1 (fun z => ratio d (X z)) p :=
  (diff_offset hd hx contDiffAt_const ha ⟨zero_le_one,le_rfl⟩).mul
    (diff_rel (contDiffAt_const.mul (diff_time hx ha.2)))

theorem diff_driftRatio (hd : 4 ≤ d) (hx : ContDiffAt ℝ 1 X p)
    (ha : X p ∈ Ico (0:ℝ) 1) : ContDiffAt ℝ 1 (fun z => driftRatio d (X z)) p :=
  ((contDiffAt_const.mul (diff_time hx ha.2)).exp.mul
    (diff_offset hd hx contDiffAt_const ha ⟨zero_le_one,le_rfl⟩)).mul
    (diff_rel (contDiffAt_const.mul (diff_time hx ha.2)))

theorem diff_var (hd : 4 ≤ d) (hx : ContDiffAt ℝ 1 X p)
    (ha : X p ∈ Ico (0:ℝ) 1) (l : ℝ) :
    ContDiffAt ℝ 1 (fun z => baseVar d l (X z)) p := by
  refine ContDiffAt.div (f:=fun z => ratio d (X z)+beta d*(1-l*X z)*driftRatio d (X z))
    (g:=fun z => damp (1+beta d) (time (X z))) ?_ ?_
    (Vista.damp_pos (1+beta d) (time (X p))).ne'
  · exact (diff_ratio hd hx ha).add
      ((contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul hx))).mul
        (diff_driftRatio hd hx ha))
  exact (contDiffAt_const.mul (diff_time hx ha.2)).exp

theorem diff_attenuation (j : ℝ) (hu : ContDiffAt ℝ 1 U p) (hh : ContDiffAt ℝ 1 H p) :
    ContDiffAt ℝ 1 (fun z => attenuation j (U z) (H z)) p :=
  (contDiffAt_const.mul hu).sub (contDiffAt_const.mul hh)

theorem diff_kick (j : ℝ) (hu : ContDiffAt ℝ 1 U p) (hh : ContDiffAt ℝ 1 H p) :
    ContDiffAt ℝ 1 (fun z => kick j (U z) (H z)) p :=
  (diff_attenuation j hu hh).exp.mul (diff_rel (contDiffAt_const.mul hh))

theorem diff_part {M A B : E → ℝ} (j l : ℝ)
    (hm : ContDiffAt ℝ 1 M p) (hu : ContDiffAt ℝ 1 U p) (hh : ContDiffAt ℝ 1 H p)
    (ha : ContDiffAt ℝ 1 A p) (hb : ContDiffAt ℝ 1 B p) :
    ContDiffAt ℝ 1 (fun z => hotPart j l (M z) (U z) (H z) (A z) (B z)) p := by
  have hr := diff_attenuation j hu hh
  exact (((ha.neg.mul (diff_rel₂ (contDiffAt_const.mul hh))).add
      ((ha.add (contDiffAt_const.mul hb)).mul (diff_rel hr))).add
      (((hr.exp.mul contDiffAt_const).mul ha).mul
        (diff_rel₂ (contDiffAt_const.mul hh)))).add
      ((contDiffAt_const.mul hm).mul (diff_kick j hu hh))

#print axioms diff_part
#print axioms diff_var

end Intrinsic
end
end Landau.Sharp
