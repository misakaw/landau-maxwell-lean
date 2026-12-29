module
public import Sharp.Intrinsic29Rate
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
theorem instant_one (hd : 4 ≤ d) (ξ : ℝ) : instant d ξ 1 = time ξ := by
  rw [instant,one_mul,width,Arch.rewind_clock hd]

@[simp] theorem instant_zero (d : ℕ) (r : ℝ) : instant d 0 r = 0 := by
  simp [instant,rewind,cutoff]

@[simp] theorem lapse_at (d : ℕ) (ξ r : ℝ) : lapse d ξ r 0 = 0 := by
  simp [lapse]

theorem instant_eq (hd : 4 ≤ d) (ξ r : ℝ) :
    2*instant d ξ r = width d ξ * offset d ξ r := by
  have ha : instant d ξ r = -Real.log (1-distance d ξ r)/(2*(1-beta d)) := rfl
  rw [ha,← log_sub,offset,distance]
  have hp := gap hd
  field_simp

theorem jump_complement (hd : 4 ≤ d) (ha : Valid ξ r h) :
    1-jump d ξ r h = (1-distance d ξ (r+h))/(1-distance d ξ r) := by
  have hp := sub_pos.mpr (distance_mem hd ha.width ha.base).2
  rw [jump,speed,← div_eq_mul_inv,one_sub_div hp.ne']
  congr 1
  unfold distance
  ring

/-- This equality has no lower cutoff on the moving width. -/
theorem lapse_eq_pace (hd : 4 ≤ d) (ha : Valid ξ r h) :
    2*lapse d ξ r h = h*width d ξ*pace d ξ r h := by
  have hp := gap hd
  have he := log_sub (jump d ξ r h)
  rw [jump_complement hd ha,Real.log_div
    (sub_pos.mpr (distance_mem hd ha.width ha.last).2).ne'
    (sub_pos.mpr (distance_mem hd ha.width ha.base).2).ne'] at he
  have h₁ (a : ℝ) : instant d ξ a =
      -Real.log (1-distance d ξ a)/(2*(1-beta d)) := rfl
  rw [lapse,h₁,h₁]
  calc
    _ = -(Real.log (1-distance d ξ (r+h))-Real.log (1-distance d ξ r))/(1-beta d) := by
      field_simp
      ring
    _ = _ := by
      rw [← he,pace,jump]
      rw [show distance d ξ h = (1-beta d)*(h*width d ξ) from rfl]
      field_simp

theorem lapse_pos (hd : 4 ≤ d) (ha : Valid ξ r h) (hξ : 0 < ξ) (hh : 0 < h) :
    0 < lapse d ξ r h := by
  have he : 0 < 2*lapse d ξ r h := by
    rw [lapse_eq_pace hd ha]
    exact mul_pos (mul_pos hh (width_pos hd ⟨hξ,ha.width.2⟩)) (pace_pos hd ha)
  linarith only [he]

theorem speed_exp (hd : 4 ≤ d) (hξ : ξ ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    speed d ξ r = Real.exp (2*(1-beta d)*instant d ξ r) := by
  have hp := gap hd
  have ha : instant d ξ r = -Real.log (1-distance d ξ r)/(2*(1-beta d)) := rfl
  rw [ha,mul_div_cancel₀ _ (by positivity),Real.exp_neg,
    Real.exp_log (sub_pos.mpr (distance_mem hd hξ hr).2)]
  rfl

#print axioms instant_eq
#print axioms lapse_eq_pace
#print axioms speed_exp

end Intrinsic
end
end Landau.Sharp
