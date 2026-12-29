module
public import Sharp.Intrinsic29Grid
public import Sharp.Intrinsic29Slopes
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
structure Valid (ξ r h : ℝ) : Prop where
  width : ξ ∈ Ico 0 1
  start : 0 ≤ r
  span : 0 ≤ h
  edge : r+h ≤ 1

theorem Valid.base (ha : Valid ξ r h) : r ∈ Icc (0:ℝ) 1 :=
  ⟨ha.start,(le_add_of_nonneg_right ha.span).trans ha.edge⟩

theorem Valid.last (ha : Valid ξ r h) : r+h ∈ Icc (0:ℝ) 1 :=
  ⟨add_nonneg ha.start ha.span,ha.edge⟩

theorem valid_step (hξ : ξ ∈ Ico (0:ℝ) 1) (g : Grid 1) (hi : i < g.size) :
    Valid ξ (g.time i) (g.dt i) :=
  ⟨hξ,(g.mem hi.le).1,g.nonneg hi,by rw [g.shift];exact (g.mem hi).2⟩

@[simp] theorem time_zero : time 0 = 0 := by simp [time]
@[simp] theorem width_zero (d : ℕ) : width d 0 = 0 := by simp [width,clock,damp]

theorem width_nonneg (hd : 4 ≤ d) (hξ : ξ ∈ Ico (0:ℝ) 1) :
    0 ≤ width d ξ := by
  rcases hξ.1.eq_or_lt with he|hp
  · rw [← he,width_zero]
  exact (width_pos hd ⟨hp,hξ.2⟩).le

def distance (d : ℕ) (ξ r : ℝ) := (1-beta d)*(r*width d ξ)
def speed (d : ℕ) (ξ r : ℝ) := (1-distance d ξ r)⁻¹
def jump (d : ℕ) (ξ r h : ℝ) := distance d ξ h*speed d ξ r
def pace (d : ℕ) (ξ r h : ℝ) := speed d ξ r * logrel (jump d ξ r h)
def offset (d : ℕ) (ξ r : ℝ) := r * logrel (distance d ξ r)

theorem distance_mem (hd : 4 ≤ d) (hξ : ξ ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    distance d ξ r ∈ Ico (0:ℝ) 1 := by
  have hh := width_nonneg hd hξ
  refine ⟨mul_nonneg (gap hd).le (mul_nonneg hr.1 hh),?_⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hh hr.2) (gap hd).le) ?_
  have he := Arch.cutoff_clock hd (time ξ)
  rw [cutoff] at he
  apply sub_pos.mp
  rw [width,he]
  exact Vista.damp_pos _ _

theorem speed_pos (hd : 4 ≤ d) (hξ : ξ ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    0 < speed d ξ r := inv_pos.mpr (sub_pos.mpr (distance_mem hd hξ hr).2)

theorem jump_mem (hd : 4 ≤ d) (ha : Valid ξ r h) :
    jump d ξ r h ∈ Ico (0:ℝ) 1 := by
  have hb := (distance_mem hd ha.width ha.base).2
  have hc := (distance_mem hd ha.width ha.last).2
  have hd' := distance_mem hd ha.width
    (show h ∈ Icc (0:ℝ) 1 from ⟨ha.span,(le_add_of_nonneg_left ha.start).trans ha.edge⟩)
  rw [jump,speed,← div_eq_mul_inv]
  refine ⟨div_nonneg hd'.1 (sub_pos.mpr hb).le,(div_lt_one (sub_pos.mpr hb)).mpr ?_⟩
  rw [lt_sub_iff_add_lt]
  convert hc using 1
  unfold distance
  ring

theorem pace_pos (hd : 4 ≤ d) (ha : Valid ξ r h) :
    0 < pace d ξ r h :=
  mul_pos (speed_pos hd ha.width ha.base)
    (logrel_pos (jump_mem hd ha).1 (jump_mem hd ha).2)

@[simp] theorem pace_at (d : ℕ) (ξ r : ℝ) : pace d ξ r 0 = speed d ξ r := by
  simp [pace,jump,distance]

@[simp] theorem speed_zero (d : ℕ) (r : ℝ) : speed d 0 r = 1 := by
  simp [speed,distance]

@[simp] theorem offset_zero (d : ℕ) (r : ℝ) : offset d 0 r = r := by
  simp [offset,distance]

#print axioms distance_mem
#print axioms pace_pos

end Intrinsic
end
end Landau.Sharp
