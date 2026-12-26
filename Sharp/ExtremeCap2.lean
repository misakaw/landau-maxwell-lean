module
public import Sharp.ExtremeFactor
public import Sharp.CubicCost
public import Sharp.ExtremeRow2
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem extreme_profile_2 {ν : Curve 2} {t : ℝ} (hv : MomentFlow ν) (ht : 0 < t) :
    ScaledD ν t ≤ (2:ℝ)+(18287/10000)+(-15203/10000)*scale t+(-3043/10000)*scale t^2+(5257/10000)*scale t^3 := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
  apply cubic_cost hv ht
  · intro r hr _ n hreg
    apply extreme_factor hv hr n hreg
    have ⟨hs,hu⟩ := scale_range hr
    have h := extreme_row_2 ⟨hs.le,hu.le⟩
    obtain ⟨hf,hy⟩ := clocks_two r
    have he := small_thermal (d := 2) (p := 4) (by norm_num [relaxationRate,order]) r
    rw [hy,he,hf]
    norm_num [order] at h ⊢
    exact h
  · intro s ha hb
    exact extreme_pos_2 ⟨ha,hb⟩

theorem extreme_cap_2 {ν : Curve 2} {t : ℝ} (hw : Weak ν) (hn : Normalized (ν 0))
    (ht : 0 < t) (hs : 271/500 ≤ scale t) : ScaledD ν t ≤ 3 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  have hu := extreme_profile_2 hm ht
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  apply hu.trans
  linarith only [extreme_le_2 ⟨hs,(scale_range ht).2.le⟩]

theorem extreme_fixed_2 {t : ℝ} (ht : 0 < t) (hs : 271/500 ≤ scale t) :
    scaledSupremum 2 t ≤ 3 :=
  (fixed_bound_iff (by norm_num) ht).mpr (fun _ hw hn => extreme_cap_2 hw hn ht hs)

end
end Landau.Sharp
