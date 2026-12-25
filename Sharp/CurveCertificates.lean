module
public import Sharp.ExactCold
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000



theorem curve_bound_2 {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    (2*(1-s)^2) * ((7/2)/(1+2*(1-s)/3+(1-s)^2/3)-5/2*s^2) ≤
      2-2*(11/5)*s+3*(4/5)*s^2 + (2-(11/5)*s+(4/5)*s^2)^2/2 := by
  have hu : 0 ≤ 1-s := sub_nonneg.mpr ht
  have hf : (0:ℝ) < (1+2*(1-s)/3+(1-s)^2/3) := by positivity
  rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hf]
  rcases le_total s (1/2) with hl|hl
  · rcases le_total s (1/4) with hm|hm
    · have hx : 0 ≤ s-(0) := by linarith
      have hy : 0 ≤ (1/4)-s := by linarith
      have hbern : 0 ≤ (4096)*((1/4)-s)^6 +
          (231424/15)*(s-(0))*((1/4)-s)^5 +
          (577536/25)*(s-(0))^2*((1/4)-s)^4 +
          (1303168/75)*(s-(0))^3*((1/4)-s)^3 +
          (513208/75)*(s-(0))^4*((1/4)-s)^2 +
          (6776/5)*(s-(0))^5*((1/4)-s) +
          (603/5)*(s-(0))^6 := by positivity
      linarith only [hbern]
    · have hx : 0 ≤ s-(1/4) := by linarith
      have hy : 0 ≤ (1/2)-s := by linarith
      have hbern : 0 ≤ (603/5)*((1/2)-s)^6 +
          (92)*(s-(1/4))*((1/2)-s)^5 +
          (39508/75)*(s-(1/4))^2*((1/2)-s)^4 +
          (184096/75)*(s-(1/4))^3*((1/2)-s)^3 +
          (90064/25)*(s-(1/4))^4*((1/2)-s)^2 +
          (54464/25)*(s-(1/4))^5*((1/2)-s) +
          (35776/75)*(s-(1/4))^6 := by positivity
      linarith only [hbern]
  · have hx : 0 ≤ s-(1/2) := by linarith
    have hy : 0 ≤ (1)-s := by linarith
    have hbern : 0 ≤ (559/75)*((1)-s)^6 +
        (1652/25)*(s-(1/2))*((1)-s)^5 +
        (5254/25)*(s-(1/2))^2*((1)-s)^4 +
        (21952/75)*(s-(1/2))^3*((1)-s)^3 +
        (15232/75)*(s-(1/2))^4*((1)-s)^2 +
        (1792/25)*(s-(1/2))^5*((1)-s) +
        (288/25)*(s-(1/2))^6 := by positivity
    linarith only [hbern]

#print axioms curve_bound_2

theorem curve_bound_3 {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    (3*(1-s)/2) * ((13/4)/(1+(1-s)/2)-5/2*s^2) ≤
      (58/25)-2*(187/100)*s+3*(2/5)*s^2 + ((58/25)-(187/100)*s+(2/5)*s^2)^2/3 := by
  have hu : 0 ≤ 1-s := sub_nonneg.mpr ht
  have hf : (0:ℝ) < (1+(1-s)/2) := by positivity
  rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hf]
  rcases le_total s (1/2) with hl|hl
  · rcases le_total s (1/4) with hm|hm
    · have hx : 0 ≤ s-(0) := by linarith
      have hy : 0 ≤ (1/4)-s := by linarith
      have hbern : 0 ≤ (829568/625)*((1/4)-s)^5 +
          (9020896/1875)*(s-(0))*((1/4)-s)^4 +
          (12806654/1875)*(s-(0))^2*((1/4)-s)^3 +
          (5926281/1250)*(s-(0))^3*((1/4)-s)^2 +
          (1206191/750)*(s-(0))^4*((1/4)-s) +
          (400468/1875)*(s-(0))^5 := by positivity
      linarith only [hbern]
    · have hx : 0 ≤ s-(1/4) := by linarith
      have hy : 0 ≤ (1/2)-s := by linarith
      have hbern : 0 ≤ (400468/1875)*((1/2)-s)^5 +
          (395681/750)*(s-(1/4))*((1/2)-s)^4 +
          (522881/1250)*(s-(1/4))^2*((1/2)-s)^3 +
          (13057/125)*(s-(1/4))^3*((1/2)-s)^2 +
          (3166/625)*(s-(1/4))^4*((1/2)-s) +
          (612/125)*(s-(1/4))^5 := by positivity
      linarith only [hbern]
  · have hx : 0 ≤ s-(1/2) := by linarith
    have hy : 0 ≤ (1)-s := by linarith
    have hbern : 0 ≤ (153/1000)*((1)-s)^5 +
        (2473/1250)*(s-(1/2))*((1)-s)^4 +
        (115139/5000)*(s-(1/2))^2*((1)-s)^3 +
        (23219/625)*(s-(1/2))^3*((1)-s)^2 +
        (12481/750)*(s-(1/2))^4*((1)-s) +
        (2/3)*(s-(1/2))^5 := by positivity
    linarith only [hbern]

#print axioms curve_bound_3

end
end Landau.Sharp
