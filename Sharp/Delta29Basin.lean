module
public import Sharp.Delta29Basic
public import Sharp.Basin29Functions
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Delta
variable {d : ℕ}

open Facet (Datum exactData params)
open Dual.SplitHeat.BeamModel (beta)
open Sill (Frame)
variable {j v s t ξ : ℝ} {Z C : ℝ → ℝ}

open Dual.SplitHeat
open Landau.Dynamics Landau.Velocity.Walk
open Vista (damp clock)
open Arch (time cutoff rewind)
open Intrinsic (baseVar)
variable {l : ℝ}

open Rill (frame Y G R)
open Basin (base z u dRaw c0)
variable (hd : 4 ≤ d)
include hd

theorem rise (ξ : ℝ) :
    u (beta d) (Intrinsic.width d ξ) = damp 1 (time ξ) := by
  have hb : base (beta d) (Intrinsic.width d ξ) = damp (1-beta d) (time ξ) :=
    Arch.cutoff_clock hd _
  rw [u,hb,Real.rpow_def_of_pos (Vista.damp_pos _ _),damp,Real.log_exp,damp]
  congr 1
  have hg := Arch.gap hd
  field_simp

theorem drift (ξ : ℝ) :
    dRaw (beta d) (Intrinsic.width d ξ) = Chord.driftWidth d (time ξ) := by
  rw [dRaw,rise hd,show Real.rpow (damp 1 (time ξ)) (1+2*beta d) =
    Real.exp (Real.log (damp 1 (time ξ))*(1+2*beta d)) from
      Real.rpow_def_of_pos (Vista.damp_pos _ _) _,
    Vista.physical_width (by omega : 2 ≤ d)]
  have he : Real.exp (Real.log (damp 1 (time ξ)) * (1+2*beta d)) =
      damp (1+2*beta d) (time ξ) := by
    rw [damp,Real.log_exp,damp]
    congr 1
    ring
  rw [he,mul_sub,mul_one,Vista.damp_add,show (1:ℝ)+(1+2*beta d)=2+2*beta d by ring]

theorem basin : ClockData d (z (beta d)) (c0 (beta d)) := by
  constructor <;> intro ξ hξ
  · have hs := Intrinsic.width_pos hd hξ
    rw [z,ite_eq_right hs.ne',Basin.zRaw,mul_div_cancel₀ _ hs.ne',rise hd,Vista.damp_one,
      sub_sub_cancel,Arch.scale_time hξ.2]
  have hs := Intrinsic.width_pos hd hξ
  have hj := (Rectangle.small hd).1
  rw [c0,ite_eq_right hs.ne',Basin.cRaw,mul_div_cancel₀ _ (by positivity),drift hd,
    rise hd,Vista.damp_one,sub_sub_cancel,Arch.scale_time hξ.2]

#print axioms basin

end Delta
end
end Landau.Sharp
