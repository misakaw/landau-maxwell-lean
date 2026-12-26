module
public import Sharp.ExtremeFactor
public import Sharp.CubicCost
public import Sharp.ExtremeRow3
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem extreme_profile_3 {ν : Curve 3} {t : ℝ} (hv : MomentFlow ν) (ht : 0 < t) :
    ScaledD ν t ≤ (3:ℝ)+(4911/2500)+(-8983/10000)*scale t+(-6769/10000)*scale t^2+(4123/10000)*scale t^3 := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 3)]
  apply cubic_cost hv ht
  · intro r hr _ n hreg
    apply extreme_factor hv hr n hreg
    have ⟨hs,hu⟩ := scale_range hr
    have h := extreme_row_3 ⟨hs.le,hu.le⟩
    obtain ⟨hf,hy⟩ := clocks_three r
    have he := small_thermal (d := 3) (p := 3) (by norm_num [relaxationRate,order]) r
    rw [hy,he,hf]
    norm_num [order] at h ⊢
    exact h
  · intro s ha hb
    exact extreme_pos_3 ⟨ha,hb⟩

theorem extreme_cap_3 {ν : Curve 3} {t : ℝ} (hw : Weak ν) (hn : Normalized (ν 0))
    (ht : 0 < t) (hs : 821/1000 ≤ scale t) : ScaledD ν t ≤ 4 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  have hu := extreme_profile_3 hm ht
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  apply hu.trans
  linarith only [extreme_le_3 ⟨hs,(scale_range ht).2.le⟩]

theorem extreme_fixed_3 {t : ℝ} (ht : 0 < t) (hs : 821/1000 ≤ scale t) :
    scaledSupremum 3 t ≤ 4 :=
  (fixed_bound_iff (by norm_num) ht).mpr (fun _ hw hn => extreme_cap_3 hw hn ht hs)

end
end Landau.Sharp
