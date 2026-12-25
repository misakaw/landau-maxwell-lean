module
public import Sharp.SmallProfile
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem plane_cap {ν : Curve 2} (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t)
    (hs : 7/12 ≤ scale t) : ScaledD ν t ≤ 3 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  have hu := plane_profile hm ht
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  apply hu.trans
  have hl := (scale_range ht).2
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl.le)]

theorem space_cap {ν : Curve 3} (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t)
    (hs : 7/8 ≤ scale t) : ScaledD ν t ≤ 4 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  have hu := space_profile hm ht
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  apply hu.trans
  have hl := (scale_range ht).2
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl.le)]

#print axioms plane_cap
#print axioms space_cap

end
end Landau.Sharp
