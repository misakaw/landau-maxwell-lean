module
public import Sharp.Intrinsic29Entries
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
/-- The independent variable of the path coefficients is intrinsic
clock time. The endpoint clock will be multiplied by r in [0,1]. -/
def β (d : ℕ) (t : ℝ) := (cutoff d t)⁻¹
def Y (d : ℕ) (t : ℝ) := Real.exp (2*rewind d t)
def W (d : ℕ) (t : ℝ) := Real.exp (-4*beta d*rewind d t)
def G (d : ℕ) (t : ℝ) := (Y d t)^2-Y d t
def R (d : ℕ) (t : ℝ) := (Y d t-W d t)/(1+2*beta d)

def positive (d : ℕ) (ξ r : ℝ) := 0 < cutoff d (r*Intrinsic.width d ξ)

theorem valid (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    positive d ξ r :=
  sub_pos.mpr (Intrinsic.distance_mem hd (Ioo_subset_Ico_self hξ) hr).2

theorem speed_eq (d : ℕ) (ξ r : ℝ) :
    speed d ξ r = β d (r*Intrinsic.width d ξ) := rfl

theorem β_pos (ht : 0 < cutoff d S) : 0 < β d S := inv_pos.mpr ht
theorem cancel (ht : 0 < cutoff d S) : cutoff d S * β d S = 1 := mul_inv_cancel₀ ht.ne'
theorem cancel' (ht : 0 < cutoff d S) : β d S * cutoff d S = 1 := inv_mul_cancel₀ ht.ne'

theorem dcut (d : ℕ) (t : ℝ) : HasDerivAt (cutoff d) (-(1-beta d)) t := by
  simpa only [cutoff,mul_one] using! ((hasDerivAt_id' t).const_mul (1-beta d)).const_sub 1

theorem dβ (ht : 0 < cutoff d S) :
    HasDerivAt (β d) ((1-beta d)*(β d S)^2) S := by
  have h := (dcut d S).inv ht.ne'
  convert h using 1
  · rfl
  simp [β,div_eq_mul_inv,inv_pow]

theorem dtime (hd : 4 ≤ d) (ht : 0 < cutoff d S) :
    HasDerivAt (rewind d) (β d S/2) S := by
  have hl := (((dcut d S).log ht.ne').neg).div_const (2*(1-beta d))
  have hp := Arch.gap hd
  convert hl using 1
  · rfl
  unfold β
  field_simp

theorem dY (hd : 4 ≤ d) (ht : 0 < cutoff d S) :
    HasDerivAt (Y d) (β d S*Y d S) S := by
  convert ((dtime hd ht).const_mul 2).exp using 1
  · rfl
  unfold Y
  ring

theorem dW (hd : 4 ≤ d) (ht : 0 < cutoff d S) :
    HasDerivAt (W d) (-2*beta d*β d S*W d S) S := by
  convert ((dtime hd ht).const_mul (-4*beta d)).exp using 1
  · rfl
  unfold W
  ring

theorem dG (hd : 4 ≤ d) (ht : 0 < cutoff d S) :
    HasDerivAt (G d) (β d S*(G d S+(Y d S)^2)) S := by
  convert ((dY hd ht).pow 2).sub (dY hd ht) using 1
  · rfl
  unfold G
  norm_num
  ring

theorem dR (hd : 4 ≤ d) (ht : 0 < cutoff d S) :
    HasDerivAt (R d) (β d S*(R d S+W d S)) S := by
  have hj := (Rectangle.small hd).1
  convert ((dY hd ht).sub (dW hd ht)).div_const (1+2*beta d) using 1
  · rfl
  unfold R
  field_simp
  ring

#print axioms dG
#print axioms dR

end Rill
end
end Landau.Sharp
