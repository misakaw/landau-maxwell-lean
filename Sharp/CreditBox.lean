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


private def creditColumn0 (s : ℝ) :=
    (300) +
      (59966)*s +
      (-181184)*s^2 +
      (91090)*s^3 +
      (105408)*s^4 +
      (-50580)*s^5

private theorem creditColumn0_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ creditColumn0 s := by
  unfold creditColumn0
  have hn := hs.1
  have hp := hs.2
  rcases le_total s (1/2) with u0|u0
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (76800)*((1/2)-s)^8 +
        (8290048)*(s-(0))*((1/2)-s)^7 +
        (44284160)*(s-(0))^2*((1/2)-s)^6 +
        (98829632)*(s-(0))^3*((1/2)-s)^5 +
        (116347968)*(s-(0))^4*((1/2)-s)^4 +
        (76523232)*(s-(0))^5*((1/2)-s)^3 +
        (27456416)*(s-(0))^6*((1/2)-s)^2 +
        (4875872)*(s-(0))^7*((1/2)-s) +
        (353440)*(s-(0))^8 := by positivity
    linarith only [hw]
  rcases le_total s (3/4) with u1|u1
  · have ha : 0 ≤ s-(1/2) := by linarith
    have hb : 0 ≤ (3/4)-s := by linarith
    have hw : 0 ≤ (90480640)*((3/4)-s)^8 +
        (461656064)*(s-(1/2))*((3/4)-s)^7 +
        (904318976)*(s-(1/2))^2*((3/4)-s)^6 +
        (977719296)*(s-(1/2))^3*((3/4)-s)^5 +
        (1142742528)*(s-(1/2))^4*((3/4)-s)^4 +
        (1785873152)*(s-(1/2))^5*((3/4)-s)^3 +
        (1874892032)*(s-(1/2))^6*((3/4)-s)^2 +
        (992704768)*(s-(1/2))^7*((3/4)-s) +
        (205519104)*(s-(1/2))^8 := by positivity
    linarith only [hw]
  have ha : 0 ≤ s-(3/4) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (205519104)*((1)-s)^8 +
      (2295600896)*(s-(3/4))*((1)-s)^7 +
      (10995164928)*(s-(3/4))^2*((1)-s)^6 +
      (29398189312)*(s-(3/4))^3*((1)-s)^5 +
      (48001594368)*(s-(3/4))^4*((1)-s)^4 +
      (49087584256)*(s-(3/4))^5*((1)-s)^3 +
      (30760689664)*(s-(3/4))^6*((1)-s)^2 +
      (10819993600)*(s-(3/4))^7*((1)-s) +
      (1638400000)*(s-(3/4))^8 := by positivity
  linarith only [hw]

private def creditColumn1 (s : ℝ) :=
    (2060) +
      (57888129/200)*s +
      (-8850398251/10000)*s^2 +
      (58116439/125)*s^3 +
      (935461703/2000)*s^4 +
      (-196399607/1000)*s^5 +
      (-35212533/2000)*s^6 +
      (18894159/2500)*s^7 +
      (-2131947/2000)*s^8

private theorem creditColumn1_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ creditColumn1 s := by
  unfold creditColumn1
  have hn := hs.1
  have hp := hs.2
  rcases le_total s (1/2) with u0|u0
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (527360)*((1/2)-s)^8 +
        (1031682064/25)*(s-(0))*((1/2)-s)^7 +
        (135913968196/625)*(s-(0))^2*((1/2)-s)^6 +
        (301606955816/625)*(s-(0))^3*((1/2)-s)^5 +
        (70730474131/125)*(s-(0))^4*((1/2)-s)^4 +
        (46314616869/125)*(s-(0))^5*((1/2)-s)^3 +
        (66020265807/500)*(s-(0))^6*((1/2)-s)^2 +
        (14491810078/625)*(s-(0))^7*((1/2)-s) +
        (16671431933/10000)*(s-(0))^8 := by positivity
    linarith only [hw]
  rcases le_total s (3/4) with u1|u1
  · have ha : 0 ≤ s-(1/2) := by linarith
    have hb : 0 ≤ (3/4)-s := by linarith
    have hw : 0 ≤ (266742910928/625)*((3/4)-s)^8 +
        (1345963241152/625)*(s-(1/2))*((3/4)-s)^7 +
        (2609431908192/625)*(s-(1/2))^2*((3/4)-s)^6 +
        (2892195495648/625)*(s-(1/2))^3*((3/4)-s)^5 +
        (749293209466/125)*(s-(1/2))^4*((3/4)-s)^4 +
        (6072756868844/625)*(s-(1/2))^5*((3/4)-s)^3 +
        (6316391051776/625)*(s-(1/2))^6*((3/4)-s)^2 +
        (3308198491036/625)*(s-(1/2))^7*((3/4)-s) +
        (10881304195529/10000)*(s-(1/2))^8 := by positivity
    linarith only [hw]
  have ha : 0 ≤ s-(3/4) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (10881304195529/10000)*((1)-s)^8 +
      (7573105704493/625)*(s-(3/4))*((1)-s)^7 +
      (1446829661839/25)*(s-(3/4))^2*((1)-s)^6 +
      (96511779980256/625)*(s-(3/4))^3*((1)-s)^5 +
      (6295923066496/25)*(s-(3/4))^4*((1)-s)^4 +
      (32181348266496/125)*(s-(3/4))^5*((1)-s)^3 +
      (807051447296/5)*(s-(3/4))^6*((1)-s)^2 +
      (1421176356864/25)*(s-(3/4))^7*((1)-s) +
      (8625127424)*(s-(3/4))^8 := by positivity
  linarith only [hw]

private def creditColumn2 (s : ℝ) :=
    (5343) +
      (1126421269/2000)*s +
      (-8755524099/5000)*s^2 +
      (616708502/625)*s^3 +
      (8061979913/10000)*s^4 +
      (-3024008771/10000)*s^5 +
      (-12663707/250)*s^6 +
      (115889787/5000)*s^7 +
      (-6542523/2000)*s^8

private theorem creditColumn2_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ creditColumn2 s := by
  unfold creditColumn2
  have hn := hs.1
  have hp := hs.2
  rcases le_total s (1/2) with u0|u0
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (1367808)*((1/2)-s)^8 +
        (10379178152/125)*(s-(0))*((1/2)-s)^7 +
        (269290402528/625)*(s-(0))^2*((1/2)-s)^6 +
        (593536661272/625)*(s-(0))^3*((1/2)-s)^5 +
        (692903824953/625)*(s-(0))^4*((1/2)-s)^4 +
        (904123673333/1250)*(s-(0))^5*((1/2)-s)^3 +
        (321047127943/1250)*(s-(0))^6*((1/2)-s)^2 +
        (112531214761/2500)*(s-(0))^7*((1/2)-s) +
        (6567924473/2000)*(s-(0))^8 := by positivity
    linarith only [hw]
  rcases le_total s (3/4) with u1|u1
  · have ha : 0 ≤ s-(1/2) := by linarith
    have hb : 0 ≤ (3/4)-s := by linarith
    have hw : 0 ≤ (105086791568/125)*((3/4)-s)^8 +
        (2704208621728/625)*(s-(1/2))*((3/4)-s)^7 +
        (222614371136/25)*(s-(1/2))^2*((3/4)-s)^6 +
        (7155415387384/625)*(s-(1/2))^3*((3/4)-s)^5 +
        (10155185590698/625)*(s-(1/2))^4*((3/4)-s)^4 +
        (15136550738902/625)*(s-(1/2))^5*((3/4)-s)^3 +
        (585144371962/25)*(s-(1/2))^6*((3/4)-s)^2 +
        (14714848041137/1250)*(s-(1/2))^7*((3/4)-s) +
        (23664137568897/10000)*(s-(1/2))^8 := by positivity
    linarith only [hw]
  have ha : 0 ≤ s-(3/4) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (23664137568897/10000)*((1)-s)^8 +
      (32613427096657/1250)*(s-(3/4))*((1)-s)^7 +
      (15454727198674/125)*(s-(3/4))^2*((1)-s)^6 +
      (40995799010212/125)*(s-(3/4))^3*((1)-s)^5 +
      (332917140208288/625)*(s-(3/4))^4*((1)-s)^4 +
      (339427483828224/625)*(s-(3/4))^5*((1)-s)^3 +
      (42498791937024/125)*(s-(3/4))^6*((1)-s)^2 +
      (14961190449152/125)*(s-(3/4))^7*((1)-s) +
      (90843185152/5)*(s-(3/4))^8 := by positivity
  linarith only [hw]

private def creditColumn3 (s : ℝ) :=
    (6674) +
      (1106875647/2000)*s +
      (-17566037933/10000)*s^2 +
      (2711160991/2500)*s^3 +
      (1332032597/2000)*s^4 +
      (-473911007/2000)*s^5 +
      (-45087699/1000)*s^6 +
      (118456757/5000)*s^7 +
      (-418233/125)*s^8

private theorem creditColumn3_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ creditColumn3 s := by
  unfold creditColumn3
  have hn := hs.1
  have hp := hs.2
  rcases le_total s (1/2) with u0|u0
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (1708544)*((1/2)-s)^8 +
        (10563549176/125)*(s-(0))*((1/2)-s)^7 +
        (269560549428/625)*(s-(0))^2*((1/2)-s)^6 +
        (589678961016/625)*(s-(0))^3*((1/2)-s)^5 +
        (137103806489/125)*(s-(0))^4*((1/2)-s)^4 +
        (35719253189/50)*(s-(0))^5*((1/2)-s)^3 +
        (31779918578/125)*(s-(0))^6*((1/2)-s)^2 +
        (112879701959/2500)*(s-(0))^7*((1/2)-s) +
        (8632765281/2500)*(s-(0))^8 := by positivity
    linarith only [hw]
  have ha : 0 ≤ s-(1/2) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (8632765281/2500)*((1)-s)^8 +
      (25244542537/2500)*(s-(1/2))*((1)-s)^7 +
      (11076127803/1250)*(s-(1/2))^2*((1)-s)^6 +
      (113400840301/1250)*(s-(1/2))^3*((1)-s)^5 +
      (54036619754/125)*(s-(1/2))^4*((1)-s)^4 +
      (523102138072/625)*(s-(1/2))^5*((1)-s)^3 +
      (504281583388/625)*(s-(1/2))^6*((1)-s)^2 +
      (242815896288/625)*(s-(1/2))^7*((1)-s) +
      (1870662464/25)*(s-(1/2))^8 := by positivity
  linarith only [hw]

private def creditColumn4 (s : ℝ) :=
    (4059) +
      (68796959/250)*s +
      (-4470836913/5000)*s^2 +
      (6131051087/10000)*s^3 +
      (160830637/625)*s^4 +
      (-497464167/5000)*s^5 +
      (-17234819/2000)*s^6 +
      (5044411/625)*s^7 +
      (-142572/125)*s^8

private theorem creditColumn4_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ creditColumn4 s := by
  unfold creditColumn4
  have hn := hs.1
  have hp := hs.2
  rcases le_total s (1/2) with u0|u0
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (1039104)*((1/2)-s)^8 +
        (5442109376/125)*(s-(0))*((1/2)-s)^7 +
        (136522812856/625)*(s-(0))^2*((1/2)-s)^6 +
        (59269226966/125)*(s-(0))^3*((1/2)-s)^5 +
        (343370112302/625)*(s-(0))^4*((1/2)-s)^4 +
        (223977393061/625)*(s-(0))^5*((1/2)-s)^3 +
        (322185127149/2500)*(s-(0))^6*((1/2)-s)^2 +
        (5911526899/250)*(s-(0))^7*((1/2)-s) +
        (4894128853/2500)*(s-(0))^8 := by positivity
    linarith only [hw]
  have ha : 0 ≤ s-(1/2) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (4894128853/2500)*((1)-s)^8 +
      (9595396329/1250)*(s-(1/2))*((1)-s)^7 +
      (1708551713/100)*(s-(1/2))^2*((1)-s)^6 +
      (49299771132/625)*(s-(1/2))^3*((1)-s)^5 +
      (168660338467/625)*(s-(1/2))^4*((1)-s)^4 +
      (11814247786/25)*(s-(1/2))^5*((1)-s)^3 +
      (273449419008/625)*(s-(1/2))^6*((1)-s)^2 +
      (129252198008/625)*(s-(1/2))^7*((1)-s) +
      (987736448/25)*(s-(1/2))^8 := by positivity
  linarith only [hw]

private def creditColumn5 (s : ℝ) :=
    (968) +
      (27743001/500)*s +
      (-23101573/125)*s^2 +
      (283065607/2000)*s^3 +
      (70375721/2000)*s^4 +
      (-95593/5)*s^5 +
      (427716/125)*s^6

private theorem creditColumn5_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ creditColumn5 s := by
  unfold creditColumn5
  have hn := hs.1
  have hp := hs.2
  rcases le_total s (1/2) with u0|u0
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (247808)*((1/2)-s)^8 +
        (1135584032/125)*(s-(0))*((1/2)-s)^7 +
        (5603259552/125)*(s-(0))^2*((1/2)-s)^6 +
        (12073079854/125)*(s-(0))^3*((1/2)-s)^5 +
        (13964002831/125)*(s-(0))^4*((1/2)-s)^4 +
        (9160500104/125)*(s-(0))^5*((1/2)-s)^3 +
        (3361036122/125)*(s-(0))^6*((1/2)-s)^2 +
        (649461074/125)*(s-(0))^7*((1/2)-s) +
        (59350559/125)*(s-(0))^8 := by positivity
    linarith only [hw]
  have ha : 0 ≤ s-(1/2) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (59350559/125)*((1)-s)^8 +
      (60029574/25)*(s-(1/2))*((1)-s)^7 +
      (915843694/125)*(s-(1/2))^2*((1)-s)^6 +
      (3206253576/125)*(s-(1/2))^3*((1)-s)^5 +
      (8644694471/125)*(s-(1/2))^4*((1)-s)^4 +
      (13642718442/125)*(s-(1/2))^5*((1)-s)^3 +
      (12027869332/125)*(s-(1/2))^6*((1)-s)^2 +
      (5543924888/125)*(s-(1/2))^7*((1)-s) +
      (209057344/25)*(s-(1/2))^8 := by positivity
  linarith only [hw]

theorem credit_certificate {m s : ℝ} (hm : m ∈ Icc (0:ℝ) (1/10)) (hs : s ∈ Icc (0:ℝ) 1) :
    (1+m)^2*(1-2*m*s)*(3+m/2-5/2*s*tiltBand m s) ≤
      tiltBand m s * ridgeSource m s := by
  have hm₁ := sub_nonneg.mpr hm.2
  have hm₀ := sub_nonneg.mpr hm.1
  have h0 := mul_nonneg (creditColumn0_pos hs)
    (show 0 ≤ (m-(0))^0*((1/10)-m)^5 by positivity)
  have h1 := mul_nonneg (creditColumn1_pos hs)
    (show 0 ≤ (m-(0))^1*((1/10)-m)^4 by positivity)
  have h2 := mul_nonneg (creditColumn2_pos hs)
    (show 0 ≤ (m-(0))^2*((1/10)-m)^3 by positivity)
  have h3 := mul_nonneg (creditColumn3_pos hs)
    (show 0 ≤ (m-(0))^3*((1/10)-m)^2 by positivity)
  have h4 := mul_nonneg (creditColumn4_pos hs)
    (show 0 ≤ (m-(0))^4*((1/10)-m)^1 by positivity)
  have h5 := mul_nonneg (creditColumn5_pos hs)
    (show 0 ≤ (m-(0))^5*((1/10)-m)^0 by positivity)
  unfold creditColumn0 at h0
  unfold creditColumn1 at h1
  unfold creditColumn2 at h2
  unfold creditColumn3 at h3
  unfold creditColumn4 at h4
  unfold creditColumn5 at h5
  unfold tiltBand flatBand tiltSlope ridgeSource ridge ridgeA ridgeB ridgeC
  linarith only [h0, h1, h2, h3, h4, h5]

#print axioms credit_certificate

end
end Landau.Sharp
