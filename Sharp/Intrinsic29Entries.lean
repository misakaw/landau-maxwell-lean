module
public import Sharp.Intrinsic29HeatDiff
public import Sharp.Intrinsic29Continuous
public import Sharp.Intrinsic29Partial
public import Mathlib.Tactic.DeriveFintype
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
variable {p : Args}
inductive Term
  | width | hot | cold | bias | expand | project | hotHeat | coldHeat
  deriving DecidableEq, Fintype

def component (d : ℕ) (l : ℝ) : Term → ℝ → ℝ → ℝ → ℝ
  | .width => fun ξ _ _ => width d ξ
  | .hot => outHot d
  | .cold => outCold d
  | .bias => bias d
  | .expand => expand d
  | .project => project d
  | .hotHeat => fun ξ r θ => hotHeat d l ξ r (θ^2)
  | .coldHeat => fun ξ r θ => coldHeat d l ξ r (θ^2)

def entries (d : ℕ) (l ξ r θ : ℝ) (b : Term) :=
  component d l b ξ r θ

def variation (d : ℕ) (l ξ r θ : ℝ) (b : Term) :=
  deriv (fun v => component d l b v r θ) ξ

theorem component_diff (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (ha : Valid p.1 p.2.1 (p.2.2^2)) (hp : 0 < p.1) (b : Term) :
    ContDiffAt ℝ 1 (value (component d l b)) p := by
  have hx : ContDiffAt ℝ 1 (fun z : Args => z.1) p := by fun_prop
  have hr : ContDiffAt ℝ 1 (fun z : Args => z.2.1) p := by fun_prop
  have hu : ContDiffAt ℝ 1 (fun z : Args => z.2.2) p := by fun_prop
  cases b
  · exact diff_width d hx ha.width.2
  · exact diff_outHot hd hx hr hu ha hp
  · exact diff_outCold hd hx hr hu ha hp
  · exact diff_bias hd hx hr hu ha hp
  · exact diff_expand hd hx hr hu ha
  · exact diff_project hd hx hr hu ha hp
  · exact diff_hotHeat hd hx hr (hu.pow 2) ha hl
  · exact diff_coldHeat hd hx hr (hu.pow 2) ha hl

theorem component_cont (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (ha : Valid p.1 p.2.1 (p.2.2^2)) (b : Term) :
    ContinuousAt (value (component d l b)) p := by
  have hx : ContDiffAt ℝ 1 (fun z : Args => z.1) p := by fun_prop
  have hr : ContDiffAt ℝ 1 (fun z : Args => z.2.1) p := by fun_prop
  have hu : ContDiffAt ℝ 1 (fun z : Args => z.2.2) p := by fun_prop
  cases b
  · exact (diff_width d hx ha.width.2).continuousAt
  · exact outHot_cont hd hx hr hu ha
  · exact outCold_cont hd hx hr hu ha
  · exact bias_cont hd hx hr hu ha
  · exact (diff_expand hd hx hr hu ha).continuousAt
  · exact project_cont hd hx hr hu ha
  · exact (diff_hotHeat hd hx hr (hu.pow 2) ha hl).continuousAt
  · exact (diff_coldHeat hd hx hr (hu.pow 2) ha hl).continuousAt

#print axioms component_diff
#print axioms component_cont

end Intrinsic
end
end Landau.Sharp
