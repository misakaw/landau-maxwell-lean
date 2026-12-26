module
public import Sharp.ExtremeFactor
public import Sharp.CubicCost
public import Sharp.ExtremeRow4
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem extreme_profile_4 {ν : Curve 4} {t : ℝ} (hv : MomentFlow ν) (ht : 0 < t) :
    ScaledD ν t ≤ (4:ℝ)+(5207/2500)+(-1513/2000)*scale t+(-5881/10000)*scale t^2+(243/1000)*scale t^3 := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 4)]
  apply cubic_cost hv ht
  · intro r hr _ n hreg
    apply extreme_factor hv hr n hreg
    obtain ⟨x,hp,hq,hs,hy,he,hf⟩ := four_clocks hr
    have h := extreme_row_4 ⟨hp.le,hq.le⟩
    rw [hs,hy,he,hf]
    norm_num [order] at h ⊢
    exact h
  · intro s ha hb
    exact extreme_pos_4 ⟨ha,hb⟩

theorem extreme_cap_4 {ν : Curve 4} {t : ℝ} (hw : Weak ν) (hn : Normalized (ν 0))
    (ht : 0 < t) (hs : 493/500 ≤ scale t) : ScaledD ν t ≤ 5 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  have hu := extreme_profile_4 hm ht
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  apply hu.trans
  linarith only [extreme_le_4 ⟨hs,(scale_range ht).2.le⟩]

theorem extreme_fixed_4 {t : ℝ} (ht : 0 < t) (hs : 493/500 ≤ scale t) :
    scaledSupremum 4 t ≤ 5 :=
  (fixed_bound_iff (by norm_num) ht).mpr (fun _ hw hn => extreme_cap_4 hw hn ht hs)

end
end Landau.Sharp
