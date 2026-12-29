module
public import Sharp.Vista29Strip
public import Sharp.March29Grid
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}

/-- Physical time at a prescribed noise width. -/
def time (ξ : ℝ) := -Real.log (1-ξ)/2

theorem time_scale (t : ℝ) : time (scale t) = t := by
  rw [time,scale,sub_sub_cancel,Real.log_exp]
  ring

theorem scale_time (hξ : ξ < 1) : scale (time ξ) = ξ := by
  rw [scale,time,show -2*(-Real.log (1-ξ)/2) = Real.log (1-ξ) by ring,
    Real.exp_log (sub_pos.mpr hξ),sub_sub_cancel]

theorem time_pos (hξ : ξ ∈ Ioo (0:ℝ) 1) : 0 < time ξ :=
  div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hξ.2) (sub_lt_self _ hξ.1))) zero_lt_two

theorem gap (hd : 4 ≤ d) : 0 < 1-beta d := by
  linarith only [(Rectangle.small hd).2]

theorem clock_pos (hd : 4 ≤ d) (ht : 0 < t) : 0 < clock (beta d) t :=
  (Rectangle.positive ht).trans_le
    (Vista.clock_bounds ht (Ioc_subset_Icc_self (Rectangle.small hd))).1

theorem clock_inc (hd : 4 ≤ d) : StrictMono (clock (beta d)) := by
  intro s t h
  have hp := gap hd
  unfold clock damp
  apply div_lt_div_of_pos_right _ hp
  apply sub_lt_sub_left
  rw [Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_left h (by linarith only [hp])

def cutoff (d : ℕ) (r : ℝ) := 1-(1-beta d)*r

def rewind (d : ℕ) (r : ℝ) := -Real.log (cutoff d r)/(2*(1-beta d))

theorem cutoff_clock (hd : 4 ≤ d) (t : ℝ) :
    cutoff d (clock (beta d) t) = damp (1-beta d) t := by
  rw [cutoff,clock,mul_div_cancel₀ _ (gap hd).ne',sub_sub_cancel]

theorem rewind_clock (hd : 4 ≤ d) (t : ℝ) : rewind d (clock (beta d) t) = t := by
  have hp := gap hd
  rw [rewind,cutoff_clock hd,damp,Real.log_exp]
  field_simp

theorem clock_rewind (hd : 4 ≤ d) (hr : 0 < cutoff d r) :
    clock (beta d) (rewind d r) = r := by
  have hp := gap hd
  have he : damp (1-beta d) (rewind d r) = cutoff d r := by
    rw [damp,rewind,show -2*(1-beta d)*(-Real.log (cutoff d r)/(2*(1-beta d))) =
      Real.log (cutoff d r) by field_simp,Real.exp_log hr]
  rw [clock,he,cutoff,sub_sub_cancel,mul_div_cancel_left₀ _ hp.ne']

def fraction (d : ℕ) (T s : ℝ) := clock (beta d) s / clock (beta d) T

theorem fraction_mem (hd : 4 ≤ d) (hT : 0 < T) (hs : s ∈ Icc 0 T) :
    fraction d T s ∈ Icc (0:ℝ) 1 := by
  have he : clock (beta d) 0 = 0 := by simp [clock,damp]
  have hp := clock_pos hd hT
  exact ⟨div_nonneg (he.ge.trans ((clock_inc hd).monotone hs.1)) hp.le,
    (div_le_one hp).mpr ((clock_inc hd).monotone hs.2)⟩

#print axioms clock_rewind
#print axioms fraction_mem

end Arch
end
end Landau.Sharp
