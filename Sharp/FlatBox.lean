module
public import Sharp.TiltForm
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000


private def flatColumn0 (s : ℝ) :=
    (968) +
      (27743001/500)*s +
      (-23101573/125)*s^2 +
      (283065607/2000)*s^3 +
      (70375721/2000)*s^4 +
      (-95593/5)*s^5 +
      (427716/125)*s^6

private theorem flatColumn0_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ flatColumn0 s := by
  unfold flatColumn0
  have hn := hs.1
  have hp := hs.2
  rcases le_total s (1/2) with u0|u0
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (61952)*((1/2)-s)^6 +
        (268408008/125)*(s-(0))*((1/2)-s)^5 +
        (856254872/125)*(s-(0))^2*((1/2)-s)^4 +
        (2074704423/250)*(s-(0))^3*((1/2)-s)^3 +
        (2240165651/500)*(s-(0))^4*((1/2)-s)^2 +
        (132689989/125)*(s-(0))^5*((1/2)-s) +
        (59350559/500)*(s-(0))^6 := by positivity
    linarith only [hw]
  have ha : 0 ≤ s-(1/2) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (59350559/500)*((1)-s)^6 +
      (45361688/125)*(s-(1/2))*((1)-s)^5 +
      (493599631/500)*(s-(1/2))^2*((1)-s)^4 +
      (1018803781/250)*(s-(1/2))^3*((1)-s)^3 +
      (1018969929/125)*(s-(1/2))^4*((1)-s)^2 +
      (863337862/125)*(s-(1/2))^5*((1)-s) +
      (52264336/25)*(s-(1/2))^6 := by positivity
  linarith only [hw]

private def flatColumn1 (s : ℝ) :=
    (5621) +
      (44209473/125)*s +
      (-991261257/1000)*s^2 +
      (277413691/400)*s^3 +
      (81335921/400)*s^4 +
      (-22593809/200)*s^5 +
      (2547221/125)*s^6

private theorem flatColumn1_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ flatColumn1 s := by
  unfold flatColumn1
  have hn := hs.1
  have hp := hs.2
  rcases le_total s (1/2) with u0|u0
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (359744)*((1/2)-s)^6 +
        (1684511136/125)*(s-(0))*((1/2)-s)^5 +
        (5765513166/125)*(s-(0))^2*((1/2)-s)^4 +
        (15619671063/250)*(s-(0))^3*((1/2)-s)^3 +
        (20434755439/500)*(s-(0))^4*((1/2)-s)^2 +
        (6675735391/500)*(s-(0))^5*((1/2)-s) +
        (493315421/250)*(s-(0))^6 := by positivity
    linarith only [hw]
  have ha : 0 ≤ s-(1/2) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (493315421/250)*((1)-s)^6 +
      (5163834713/500)*(s-(1/2))*((1)-s)^5 +
      (12875252049/500)*(s-(1/2))^2*((1)-s)^4 +
      (11535110233/250)*(s-(1/2))^3*((1)-s)^3 +
      (7198175311/125)*(s-(1/2))^4*((1)-s)^2 +
      (4981131258/125)*(s-(1/2))^5*((1)-s) +
      (275709248/25)*(s-(1/2))^6 := by positivity
  linarith only [hw]

private def flatColumn2 (s : ℝ) :=
    (12922) +
      (1750896431/2000)*s +
      (-855406389/400)*s^2 +
      (1372892809/1000)*s^3 +
      (453136897/1000)*s^4 +
      (-20701983/80)*s^5 +
      (94239377/2000)*s^6

private theorem flatColumn2_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ flatColumn2 s := by
  unfold flatColumn2
  have hn := hs.1
  have hp := hs.2
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (12922)*((1)-s)^6 +
      (1905960431/2000)*(s-(0))*((1)-s)^5 +
      (486511021/200)*(s-(0))^2*((1)-s)^4 +
      (915875537/500)*(s-(0))^3*((1)-s)^3 +
      (172257911/250)*(s-(0))^4*((1)-s)^2 +
      (666886621/1000)*(s-(0))^5*((1)-s) +
      (7284577/20)*(s-(0))^6 := by positivity
  linarith only [hw]

private def flatColumn3 (s : ℝ) :=
    (14725) +
      (424042721/400)*s +
      (-4635097749/2000)*s^2 +
      (1373983659/1000)*s^3 +
      (490685517/1000)*s^4 +
      (-23161611/80)*s^5 +
      (106575627/2000)*s^6

private theorem flatColumn3_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ flatColumn3 s := by
  unfold flatColumn3
  have hn := hs.1
  have hp := hs.2
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (14725)*((1)-s)^6 +
      (459382721/400)*(s-(0))*((1)-s)^5 +
      (1601930069/500)*(s-(0))^2*((1)-s)^4 +
      (1499678093/500)*(s-(0))^3*((1)-s)^3 +
      (191160784/125)*(s-(0))^4*((1)-s)^2 +
      (233122597/250)*(s-(0))^5*((1)-s) +
      (19285989/50)*(s-(0))^6 := by positivity
  linarith only [hw]

private def flatColumn4 (s : ℝ) :=
    (8328) +
      (631153597/1000)*s +
      (-1260563567/1000)*s^2 +
      (347898909/500)*s^3 +
      (129685817/500)*s^4 +
      (-6359839/40)*s^5 +
      (29618573/1000)*s^6

private theorem flatColumn4_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ flatColumn4 s := by
  unfold flatColumn4
  have hn := hs.1
  have hp := hs.2
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (8328)*((1)-s)^6 +
      (681121597/1000)*(s-(0))*((1)-s)^5 +
      (1010062209/500)*(s-(0))^2*((1)-s)^4 +
      (53290988/25)*(s-(0))^3*((1)-s)^3 +
      (152479957/125)*(s-(0))^4*((1)-s)^2 +
      (76327808/125)*(s-(0))^5*((1)-s) +
      (5117752/25)*(s-(0))^6 := by positivity
  linarith only [hw]

private def flatColumn5 (s : ℝ) :=
    (1872) +
      (37076307/250)*s +
      (-34385249/125)*s^2 +
      (17838193/125)*s^3 +
      (6708884/125)*s^4 +
      (-1720009/50)*s^5 +
      (811801/125)*s^6

private theorem flatColumn5_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ flatColumn5 s := by
  unfold flatColumn5
  have hn := hs.1
  have hp := hs.2
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (1872)*((1)-s)^6 +
      (39884307/250)*(s-(0))*((1)-s)^5 +
      (123631037/250)*(s-(0))^2*((1)-s)^4 +
      (70358732/125)*(s-(0))^3*((1)-s)^3 +
      (42803504/125)*(s-(0))^4*((1)-s)^2 +
      (19186096/125)*(s-(0))^5*((1)-s) +
      (1089152/25)*(s-(0))^6 := by positivity
  linarith only [hw]

theorem flat_certificate {m s : ℝ} (hm : m ∈ Icc (1/10:ℝ) (1/5)) (hs : s ∈ Icc (0:ℝ) 1) :
    (1+m)^2*(1-2*m*s)*(3+m/2-5/2*s*flatBand m s) ≤
      flatBand m s * ridgeSource m s := by
  have hm₁ := sub_nonneg.mpr hm.2
  have hm₀ := sub_nonneg.mpr hm.1
  have h0 := mul_nonneg (flatColumn0_pos hs)
    (show 0 ≤ (m-(1/10))^0*((1/5)-m)^5 by positivity)
  have h1 := mul_nonneg (flatColumn1_pos hs)
    (show 0 ≤ (m-(1/10))^1*((1/5)-m)^4 by positivity)
  have h2 := mul_nonneg (flatColumn2_pos hs)
    (show 0 ≤ (m-(1/10))^2*((1/5)-m)^3 by positivity)
  have h3 := mul_nonneg (flatColumn3_pos hs)
    (show 0 ≤ (m-(1/10))^3*((1/5)-m)^2 by positivity)
  have h4 := mul_nonneg (flatColumn4_pos hs)
    (show 0 ≤ (m-(1/10))^4*((1/5)-m)^1 by positivity)
  have h5 := mul_nonneg (flatColumn5_pos hs)
    (show 0 ≤ (m-(1/10))^5*((1/5)-m)^0 by positivity)
  unfold flatColumn0 at h0
  unfold flatColumn1 at h1
  unfold flatColumn2 at h2
  unfold flatColumn3 at h3
  unfold flatColumn4 at h4
  unfold flatColumn5 at h5
  unfold flatBand ridgeSource ridge ridgeA ridgeB ridgeC
  linarith only [h0, h1, h2, h3, h4, h5]

#print axioms flat_certificate

end
end Landau.Sharp
