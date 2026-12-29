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

variable (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1)
  (hr : r ∈ Icc (0:ℝ) 1)

theorem exp_cancel (d : ℕ) (S : ℝ) :
    (Y d S)^2 * damp 1 (rewind d S) = Y d S := by
  rw [Y,damp,sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem exp_end (d : ℕ) (S : ℝ) :
    (Y d S)^2 * damp (2+2*beta d) (rewind d S) = W d S := by
  rw [Y,W,damp,sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem y_damp (d : ℕ) (S : ℝ) :
    (Y d S)^2 * damp 2 (rewind d S) = 1 := by
  rw [Y,damp,sq,← Real.exp_add,← Real.exp_add,← Real.exp_zero]
  congr 1
  ring

theorem travel (d : ℕ) (S : ℝ) :
    G d S = (Y d S)^2*scale (rewind d S) := by
  rw [G,← sub_sub_cancel 1 (scale (rewind d S)),← Vista.damp_one,mul_sub,
    exp_cancel,mul_one]

include hd
theorem drift (S : ℝ) :
    R d S = (Y d S)^2*Chord.driftWidth d (rewind d S) := by
  rw [Vista.physical_width (show 2 ≤ d by omega),R,← mul_div_assoc,mul_sub,
    exp_cancel,exp_end]

theorem timed (ξ : ℝ) : rewind d (Intrinsic.width d ξ) = time ξ := Arch.rewind_clock hd _

theorem cutoff_Y (ξ : ℝ) :
    cutoff d (Intrinsic.width d ξ)*(Y d (Intrinsic.width d ξ))^2*damp (1+beta d) (time ξ) = 1 := by
  have hv : cutoff d (Intrinsic.width d ξ) = damp (1-beta d) (time ξ) := Arch.cutoff_clock hd _
  rw [hv,mul_comm (damp _ _),mul_assoc,Vista.damp_add,show (1-beta d)+(1+beta d)=2 by ring,
    ← timed hd ξ,y_damp]

include hξ
theorem calibration (l : ℝ) :
    baseVar d l ξ*Intrinsic.width d ξ =
      cutoff d (Intrinsic.width d ξ)*(G d (Intrinsic.width d ξ)+beta d*A l ξ*R d (Intrinsic.width d ξ)) := by
  have hs := Intrinsic.width_pos hd hξ
  have ht := Vista.damp_pos (1+beta d) (time ξ)
  rw [Intrinsic.baseVar_eq hd hξ,travel,drift hd,timed hd,cap,A]
  field_simp
  linear_combination -(scale (time ξ)+beta d*(1-l*ξ)*Chord.driftWidth d (time ξ)) *
    cutoff_Y hd ξ

include hl
theorem normal : cold d l ξ 1 = 1 := by
  have hv := Intrinsic.baseVar_pos hd hl (Ioo_subset_Ico_self hξ)
  have hs := Intrinsic.width_pos hd hξ
  simp only [cold,one_mul,← calibration hd hξ]
  exact div_self (mul_pos hv hs).ne'

#print axioms normal

end Rill
end
end Landau.Sharp
