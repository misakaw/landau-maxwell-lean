module
public import Sharp.Dominant
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {t : ℝ}

theorem precise_cost_3 {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    (3*(1-s)/2) * ((13/4)/(1+(1-s)/2) - 5/2*s^2) ≤
      2289/1000-2*(1803/1000)*s+3*(9/25)*s^2 + (2289/1000-(1803/1000)*s+(9/25)*s^2)^2/3 := by
  have hu : (0:ℝ) ≤ 1-s := sub_nonneg.mpr ht
  have hf : (0:ℝ) < (1+(1-s)/2) := by positivity
  rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hf]
  rcases le_total s (467/1000) with h|h
  · have hx : 0 ≤ s-(0) := by linarith
    have hy : 0 ≤ (467/1000)-s := by linarith
    have hh : 0 ≤ (1178260500000000/22211833167107)*(s-(0))^0*((467/1000)-s)^5 +
        (2772293326500000/22211833167107)*(s-(0))^1*((467/1000)-s)^4 +
        (2114057117881500/22211833167107)*(s-(0))^2*((467/1000)-s)^3 +
        (1045796241845751/44423666334214)*(s-(0))^3*((467/1000)-s)^2 +
        (101218168820859/555295829177675)*(s-(0))^4*((467/1000)-s)^1 +
        (434451009405843/13882395729441875)*(s-(0))^5*((467/1000)-s)^0 := by positivity
    linarith only [hh]
  · have hx : 0 ≤ s-(467/1000) := by linarith
    have hy : 0 ≤ (1)-s := by linarith
    have hh : 0 ≤ (434451009405843/26885372773683125)*(s-(467/1000))^0*((1)-s)^5 +
        (70537297429659/1075414910947325)*(s-(467/1000))^1*((1)-s)^4 +
        (1346871552332391/86033192875786)*(s-(467/1000))^2*((1)-s)^3 +
        (1173742981401000/43016596437893)*(s-(467/1000))^3*((1)-s)^2 +
        (504934734000000/43016596437893)*(s-(467/1000))^4*((1)-s)^1 +
        (1572000000000/43016596437893)*(s-(467/1000))^5*((1)-s)^0 := by positivity
    linarith only [hh]

theorem precise_profile_3 {ν : Curve 3} (hv : MomentFlow ν) (ht : 0 < t) :
    ScaledD ν t ≤ (3:ℝ)+2289/1000-(1803/1000)*scale t+(9/25)*scale t^2 := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 3)]
  apply curve_pass hv ht
  · intro x hx n hr
    obtain ⟨hs,hu⟩ := scale_range hx
    have hp : 0 < 1-scale x := sub_pos.mpr hu
    have hh := exact_cold_slice hv hx n hr (by positivity) (clocks_three x).1
    rw [(clocks_three x).2] at hh
    have hw := precise_cost_3 hs.le hu.le
    norm_num [order] at hh hw ⊢
    exact hh.trans hw
  · intro s _ hs
    nlinarith [sq_nonneg (s-1)]

theorem precise_cap_3 {ν : Curve 3} (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t)
    (hs : 108/125 ≤ scale t) : ScaledD ν t ≤ 4 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  have hu := precise_profile_3 hm ht
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  apply hu.trans
  have hl := (scale_range ht).2
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl.le)]

end
end Landau.Sharp
