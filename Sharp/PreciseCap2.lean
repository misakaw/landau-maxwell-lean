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

theorem precise_cost_2 {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    (2*(1-s)^2) * ((7/2)/(1+2*(1-s)/3+(1-s)^2/3) - 5/2*s^2) ≤
      2039/1000-2*(2291/1000)*s+3*(4/5)*s^2 + (2039/1000-(2291/1000)*s+(4/5)*s^2)^2/2 := by
  have hu : (0:ℝ) ≤ 1-s := sub_nonneg.mpr ht
  have hf : (0:ℝ) < (1+2*(1-s)/3+(1-s)^2/3) := by positivity
  rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hf]
  rcases le_total s (73/200) with h|h
  · have hx : 0 ≤ s-(0) := by linarith
    have hy : 0 ≤ (73/200)-s := by linarith
    have hh : 0 ≤ (79073344000000/151334226289)*(s-(0))^0*((73/200)-s)^6 +
        (722727255040000/454002678867)*(s-(0))^1*((73/200)-s)^5 +
        (823260891096800/454002678867)*(s-(0))^2*((73/200)-s)^4 +
        (415327767520904/454002678867)*(s-(0))^3*((73/200)-s)^3 +
        (3932684369582521/22700133943350)*(s-(0))^4*((73/200)-s)^2 +
        (8062809971269/11350066971675)*(s-(0))^5*((73/200)-s)^1 +
        (2401127758091/22700133943350)*(s-(0))^6*((73/200)-s)^0 := by positivity
    linarith only [hh]
  · have hx : 0 ≤ s-(73/200) := by linarith
    have hy : 0 ≤ (1)-s := by linarith
    have hh : 0 ≤ (2401127758091/629380937203350)*(s-(73/200))^0*((1)-s)^6 +
        (5708216280869/314690468601675)*(s-(73/200))^1*((1)-s)^5 +
        (11788888932097721/629380937203350)*(s-(73/200))^2*((1)-s)^4 +
        (399555545640536/12587618744067)*(s-(73/200))^3*((1)-s)^3 +
        (71105331373600/4195872914689)*(s-(73/200))^4*((1)-s)^2 +
        (9469687040000/4195872914689)*(s-(73/200))^5*((1)-s)^1 +
        (457728000000/4195872914689)*(s-(73/200))^6*((1)-s)^0 := by positivity
    linarith only [hh]

theorem precise_profile_2 {ν : Curve 2} (hv : MomentFlow ν) (ht : 0 < t) :
    ScaledD ν t ≤ (2:ℝ)+2039/1000-(2291/1000)*scale t+(4/5)*scale t^2 := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
  apply curve_pass hv ht
  · intro x hx n hr
    obtain ⟨hs,hu⟩ := scale_range hx
    have hp : 0 < 1-scale x := sub_pos.mpr hu
    have hh := exact_cold_slice hv hx n hr (by positivity) (clocks_two x).1
    rw [(clocks_two x).2] at hh
    have hw := precise_cost_2 hs.le hu.le
    norm_num [order] at hh hw ⊢
    exact hh.trans hw
  · intro s _ hs
    nlinarith [sq_nonneg (s-1)]

theorem precise_cap_2 {ν : Curve 2} (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t)
    (hs : 113/200 ≤ scale t) : ScaledD ν t ≤ 3 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  have hu := precise_profile_2 hm ht
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  apply hu.trans
  have hl := (scale_range ht).2
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl.le)]

end
end Landau.Sharp
