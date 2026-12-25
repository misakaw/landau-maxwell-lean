module
public import Sharp.Frontier
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000



def rampA (m : ℝ) := 31/20+m/4
def rampC (m : ℝ) := 1/5+3*m/20
def rampB (m : ℝ) := rampA m-1+rampC m
def rampFactor (m x : ℝ) := rampA m-rampB m*x+rampC m*x^2
def rampSource (m x : ℝ) :=
  (1+m)*(2*rampA m-3*rampB m*x+4*rampC m*x^2)+m*x*rampFactor m x^2

theorem ramp_range {m x : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    x*rampFactor m x ∈ Icc (0:ℝ) 1 := by
  have h₁ : 0 ≤ rampC m := by unfold rampC;linarith [hm.1]
  have h₂ : 0 ≤ rampA m-1-rampC m*x := by
    have h := mul_le_of_le_one_right h₁ hx.2
    unfold rampA rampC at *
    linarith [hm.1]
  have h₃ : 0 ≤ 1-(rampA m-1)*x+rampC m*x^2 := by
    have hh : rampA m - 1 ≤ 1 := by unfold rampA;linarith [hm.2]
    linarith only [hx.2,mul_le_mul_of_nonneg_right hh hx.1,
      mul_nonneg h₁ (sq_nonneg x)]
  unfold rampFactor rampB
  constructor
  · exact mul_nonneg hx.1 (by
      linarith only [mul_nonneg (sub_nonneg.mpr hx.2) h₂])
  linarith only [mul_nonneg (sub_nonneg.mpr hx.2) h₃]

private def block0 (z x : ℝ) :=
    (243/5) +
      (4131/10)*x +
      (-7533/5)*x*z +
      (1215)*x*z^2 +
      (-7047/10)*x^2 +
      (2187/2)*x^2*z +
      (1215)*x^2*z^2 +
      (-1215)*x^2*z^3 +
      (1944/5)*x^3 +
      (-1944/5)*x^3*z

private theorem block0_pos {z x : ℝ} (hz : z ∈ Icc (0:ℝ) (3/5))
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ block0 z x := by
  have hz₀ := hz.1
  have hx₀ := hx.1
  have hz₁ := sub_nonneg.mpr hz.2
  have hx₁ := sub_nonneg.mpr hx.2
  have h0 : 0 ≤ ((375)*(1-x)^6 +
        (10875/2)*x*(1-x)^5 +
        (16125)*x^2*(1-x)^4 +
        (20625)*x^3*(1-x)^3 +
        (13875)*x^4*(1-x)^2 +
        (10875/2)*x^5*(1-x) +
        (1125)*x^6) *
      (3/5-z)^4 := by positivity
  have h1 : 0 ≤ ((1500)*(1-x)^6 +
        (14775)*x*(1-x)^5 +
        (69375/2)*x^2*(1-x)^4 +
        (31200)*x^3*(1-x)^3 +
        (10725)*x^4*(1-x)^2 +
        (1725)*x^5*(1-x) +
        (1575/2)*x^6) *
      z*(3/5-z)^3 := by positivity
  have h2 : 0 ≤ ((2250)*(1-x)^6 +
        (15075)*x*(1-x)^5 +
        (55125/2)*x^2*(1-x)^4 +
        (17100)*x^3*(1-x)^3 +
        (2925)*x^4*(1-x)^2 +
        (2925)*x^5*(1-x) +
        (4725/2)*x^6) *
      z^2*(3/5-z)^2 := by positivity
  have h3 : 0 ≤ ((1500)*(1-x)^6 +
        (7575)*x*(1-x)^5 +
        (27075/2)*x^2*(1-x)^4 +
        (15000)*x^3*(1-x)^3 +
        (17025)*x^4*(1-x)^2 +
        (14325)*x^5*(1-x) +
        (9675/2)*x^6) *
      z^3*(3/5-z) := by positivity
  have h4 : 0 ≤ ((375)*(1-x)^6 +
        (3675/2)*x*(1-x)^5 +
        (9075/2)*x^2*(1-x)^4 +
        (8475)*x^3*(1-x)^3 +
        (10950)*x^4*(1-x)^2 +
        (15375/2)*x^5*(1-x) +
        (4275/2)*x^6) *
      z^4 := by positivity
  unfold block0
  linarith only [h0,h1,h2,h3,h4]

private def block1 (z x : ℝ) :=
    (1458/5) +
      (450441/200)*x +
      (-38232/5)*x*z +
      (6885)*x*z^2 +
      (-789669/200)*x^2 +
      (1200339/200)*x^2*z +
      (6480)*x^2*z^2 +
      (-7290)*x^2*z^3 +
      (423063/200)*x^3 +
      (-7695/4)*x^3*z +
      (-810)*x^3*z^3 +
      (810)*x^3*z^4 +
      (28593/200)*x^4 +
      (-38313/200)*x^4*z +
      (-1053/25)*x^5 +
      (243/5)*x^5*z +
      (162/25)*x^6 +
      (-162/25)*x^6*z

private theorem block1_pos {z x : ℝ} (hz : z ∈ Icc (0:ℝ) (3/5))
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ block1 z x := by
  have hz₀ := hz.1
  have hx₀ := hx.1
  have hz₁ := sub_nonneg.mpr hz.2
  have hx₁ := sub_nonneg.mpr hx.2
  have h0 : 0 ≤ ((2250)*(1-x)^6 +
        (247025/8)*x*(1-x)^5 +
        (90175)*x^2*(1-x)^4 +
        (905925/8)*x^3*(1-x)^3 +
        (299225/4)*x^4*(1-x)^2 +
        (29375)*x^5*(1-x) +
        (12625/2)*x^6) *
      (3/5-z)^4 := by positivity
  have h1 : 0 ≤ ((9000)*(1-x)^6 +
        (176225/2)*x*(1-x)^5 +
        (1691885/8)*x^2*(1-x)^4 +
        (804795/4)*x^3*(1-x)^3 +
        (674665/8)*x^4*(1-x)^2 +
        (23375)*x^5*(1-x) +
        (16075/2)*x^6) *
      z*(3/5-z)^3 := by positivity
  have h2 : 0 ≤ ((13500)*(1-x)^6 +
        (392775/4)*x*(1-x)^5 +
        (1656255/8)*x^2*(1-x)^4 +
        (374805/2)*x^3*(1-x)^3 +
        (827295/8)*x^4*(1-x)^2 +
        (61500)*x^5*(1-x) +
        (46725/2)*x^6) *
      z^2*(3/5-z)^2 := by positivity
  have h3 : 0 ≤ ((9000)*(1-x)^6 +
        (111125/2)*x*(1-x)^5 +
        (1025255/8)*x^2*(1-x)^4 +
        (696885/4)*x^3*(1-x)^3 +
        (1408795/8)*x^4*(1-x)^2 +
        (117725)*x^5*(1-x) +
        (68725/2)*x^6) *
      z^3*(3/5-z) := by positivity
  have h4 : 0 ≤ ((2250)*(1-x)^6 +
        (116825/8)*x*(1-x)^5 +
        (339485/8)*x^2*(1-x)^4 +
        (604695/8)*x^3*(1-x)^3 +
        (677155/8)*x^4*(1-x)^2 +
        (52655)*x^5*(1-x) +
        (13535)*x^6) *
      z^4 := by positivity
  unfold block1
  linarith only [h0,h1,h2,h3,h4]

private def block2 (z x : ℝ) :=
    (3483/5) +
      (121041/25)*x +
      (-15039)*x*z +
      (15525)*x*z^2 +
      (-1787481/200)*x^2 +
      (2630259/200)*x^2*z +
      (13770)*x^2*z^2 +
      (-17280)*x^2*z^3 +
      (116478/25)*x^3 +
      (-92556/25)*x^3*z +
      (-3240)*x^3*z^3 +
      (3240)*x^3*z^4 +
      (129087/200)*x^4 +
      (-35721/40)*x^4*z +
      (-19791/100)*x^5 +
      (23139/100)*x^5*z +
      (783/25)*x^6 +
      (-783/25)*x^6*z

private theorem block2_pos {z x : ℝ} (hz : z ∈ Icc (0:ℝ) (3/5))
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ block2 z x := by
  have hz₀ := hz.1
  have hx₀ := hx.1
  have hz₁ := sub_nonneg.mpr hz.2
  have hx₁ := sub_nonneg.mpr hx.2
  have h0 : 0 ≤ ((5375)*(1-x)^6 +
        (208825/3)*x*(1-x)^5 +
        (4762925/24)*x^2*(1-x)^4 +
        (482375/2)*x^3*(1-x)^3 +
        (3678475/24)*x^4*(1-x)^2 +
        (356875/6)*x^5*(1-x) +
        (40250/3)*x^6) *
      (3/5-z)^4 := by positivity
  have h1 : 0 ≤ ((21500)*(1-x)^6 +
        (626425/3)*x*(1-x)^5 +
        (12157955/24)*x^2*(1-x)^4 +
        (989805/2)*x^3*(1-x)^3 +
        (5438125/24)*x^4*(1-x)^2 +
        (224150/3)*x^5*(1-x) +
        (147475/6)*x^6) *
      z*(3/5-z)^3 := by positivity
  have h2 : 0 ≤ ((32250)*(1-x)^6 +
        (251900)*x*(1-x)^5 +
        (4663105/8)*x^2*(1-x)^4 +
        (1243665/2)*x^3*(1-x)^3 +
        (3367175/8)*x^4*(1-x)^2 +
        (235900)*x^5*(1-x) +
        (149225/2)*x^6) *
      z^2*(3/5-z)^2 := by positivity
  have h3 : 0 ≤ ((21500)*(1-x)^6 +
        (467425/3)*x*(1-x)^5 +
        (9865265/24)*x^2*(1-x)^4 +
        (1206215/2)*x^3*(1-x)^3 +
        (14066575/24)*x^4*(1-x)^2 +
        (1062500/3)*x^5*(1-x) +
        (569725/6)*x^6) *
      z^3*(3/5-z) := by positivity
  have h4 : 0 ≤ ((5375)*(1-x)^6 +
        (129325/3)*x*(1-x)^5 +
        (817745/6)*x^2*(1-x)^4 +
        (238230)*x^3*(1-x)^3 +
        (1489495/6)*x^4*(1-x)^2 +
        (859345/6)*x^5*(1-x) +
        (208465/6)*x^6) *
      z^4 := by positivity
  unfold block2
  linarith only [h0,h1,h2,h3,h4]

private def block3 (z x : ℝ) :=
    (828) +
      (255933/50)*x +
      (-70848/5)*x*z +
      (17415)*x*z^2 +
      (-511623/50)*x^2 +
      (359631/25)*x^2*z +
      (14580)*x^2*z^2 +
      (-20250)*x^2*z^3 +
      (1043811/200)*x^3 +
      (-68607/20)*x^3*z +
      (-4860)*x^3*z^3 +
      (4860)*x^3*z^4 +
      (216459/200)*x^4 +
      (-310977/200)*x^4*z +
      (-69363/200)*x^5 +
      (20583/50)*x^5*z +
      (11313/200)*x^6 +
      (-11313/200)*x^6*z

private theorem block3_pos {z x : ℝ} (hz : z ∈ Icc (0:ℝ) (3/5))
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ block3 z x := by
  have hz₀ := hz.1
  have hx₀ := hx.1
  have hz₁ := sub_nonneg.mpr hz.2
  have hx₁ := sub_nonneg.mpr hx.2
  have h0 : 0 ≤ ((57500/9)*(1-x)^6 +
        (466975/6)*x*(1-x)^5 +
        (643075/3)*x^2*(1-x)^4 +
        (17797675/72)*x^3*(1-x)^3 +
        (877375/6)*x^4*(1-x)^2 +
        (164500/3)*x^5*(1-x) +
        (26625/2)*x^6) *
      (3/5-z)^4 := by positivity
  have h1 : 0 ≤ ((230000/9)*(1-x)^6 +
        (737150/3)*x*(1-x)^5 +
        (1788095/3)*x^2*(1-x)^4 +
        (20997785/36)*x^3*(1-x)^3 +
        (2189315/8)*x^4*(1-x)^2 +
        (292775/3)*x^5*(1-x) +
        (65625/2)*x^6) *
      z*(3/5-z)^3 := by positivity
  have h2 : 0 ≤ ((115000/3)*(1-x)^6 +
        (318550)*x*(1-x)^5 +
        (784320)*x^2*(1-x)^4 +
        (5474555/6)*x^3*(1-x)^3 +
        (5362945/8)*x^4*(1-x)^2 +
        (367650)*x^5*(1-x) +
        (214875/2)*x^6) *
      z^2*(3/5-z)^2 := by positivity
  have h3 : 0 ≤ ((230000/9)*(1-x)^6 +
        (633800/3)*x*(1-x)^5 +
        (1812685/3)*x^2*(1-x)^4 +
        (33145055/36)*x^3*(1-x)^3 +
        (21068635/24)*x^4*(1-x)^2 +
        (1507675/3)*x^5*(1-x) +
        (255675/2)*x^6) *
      z^3*(3/5-z) := by positivity
  have h4 : 0 ≤ ((57500/9)*(1-x)^6 +
        (363625/6)*x*(1-x)^5 +
        (604745/3)*x^2*(1-x)^4 +
        (25143265/72)*x^3*(1-x)^3 +
        (2796055/8)*x^4*(1-x)^2 +
        (576740/3)*x^5*(1-x) +
        (44760)*x^6) *
      z^4 := by positivity
  unfold block3
  linarith only [h0,h1,h2,h3,h4]

private def block4 (z x : ℝ) :=
    (2448/5) +
      (66348/25)*x +
      (-31344/5)*x*z +
      (9720)*x*z^2 +
      (-59307/10)*x^2 +
      (15711/2)*x^2*z +
      (7695)*x^2*z^2 +
      (-11745)*x^2*z^3 +
      (149331/50)*x^3 +
      (-75189/50)*x^3*z +
      (-3240)*x^3*z^3 +
      (3240)*x^3*z^4 +
      (159561/200)*x^4 +
      (-239673/200)*x^4*z +
      (-26847/100)*x^5 +
      (32427/100)*x^5*z +
      (1809/40)*x^6 +
      (-1809/40)*x^6*z

private theorem block4_pos {z x : ℝ} (hz : z ∈ Icc (0:ℝ) (3/5))
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ block4 z x := by
  have hz₀ := hz.1
  have hx₀ := hx.1
  have hz₁ := sub_nonneg.mpr hz.2
  have hx₁ := sub_nonneg.mpr hx.2
  have h0 : 0 ≤ ((34000/9)*(1-x)^6 +
        (388300/9)*x*(1-x)^5 +
        (6117875/54)*x^2*(1-x)^4 +
        (2165975/18)*x^3*(1-x)^3 +
        (497325/8)*x^4*(1-x)^2 +
        (577375/27)*x^5*(1-x) +
        (53750/9)*x^6) *
      (3/5-z)^4 := by positivity
  have h1 : 0 ≤ ((136000/9)*(1-x)^6 +
        (1292000/9)*x*(1-x)^5 +
        (18599375/54)*x^2*(1-x)^4 +
        (1977695/6)*x^3*(1-x)^3 +
        (3605155/24)*x^4*(1-x)^2 +
        (1496275/27)*x^5*(1-x) +
        (60050/3)*x^6) *
      z*(3/5-z)^3 := by positivity
  have h2 : 0 ≤ ((68000/3)*(1-x)^6 +
        (198800)*x*(1-x)^5 +
        (9178375/18)*x^2*(1-x)^4 +
        (3734135/6)*x^3*(1-x)^3 +
        (3807205/8)*x^4*(1-x)^2 +
        (2326025/9)*x^5*(1-x) +
        (217775/3)*x^6) *
      z^2*(3/5-z)^2 := by positivity
  have h3 : 0 ≤ ((136000/9)*(1-x)^6 +
        (1255600/9)*x*(1-x)^5 +
        (22686575/54)*x^2*(1-x)^4 +
        (11762855/18)*x^3*(1-x)^3 +
        (4929355/8)*x^4*(1-x)^2 +
        (9225325/27)*x^5*(1-x) +
        (756425/9)*x^6) *
      z^3*(3/5-z) := by positivity
  have h4 : 0 ≤ ((34000/9)*(1-x)^6 +
        (370100/9)*x*(1-x)^5 +
        (3816475/27)*x^2*(1-x)^4 +
        (243660)*x^3*(1-x)^3 +
        (2856455/12)*x^4*(1-x)^2 +
        (3428590/27)*x^5*(1-x) +
        (28740)*x^6) *
      z^4 := by positivity
  unfold block4
  linarith only [h0,h1,h2,h3,h4]

private def block5 (z x : ℝ) :=
    (576/5) +
      (13448/25)*x +
      (-4992/5)*x*z +
      (2160)*x*z^2 +
      (-6962/5)*x^2 +
      (42834/25)*x^2*z +
      (1620)*x^2*z^2 +
      (-2700)*x^2*z^3 +
      (17516/25)*x^3 +
      (-6018/25)*x^3*z +
      (-810)*x^3*z^3 +
      (810)*x^3*z^4 +
      (10887/50)*x^4 +
      (-17247/50)*x^4*z +
      (-387/5)*x^5 +
      (477/5)*x^5*z +
      (27/2)*x^6 +
      (-27/2)*x^6*z

private theorem block5_pos {z x : ℝ} (hz : z ∈ Icc (0:ℝ) (3/5))
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ block5 z x := by
  have hz₀ := hz.1
  have hx₀ := hx.1
  have hz₁ := sub_nonneg.mpr hz.2
  have hx₁ := sub_nonneg.mpr hx.2
  have h0 : 0 ≤ ((8000/9)*(1-x)^6 +
        (768200/81)*x*(1-x)^5 +
        (630250/27)*x^2*(1-x)^4 +
        (586300/27)*x^3*(1-x)^3 +
        (1340575/162)*x^4*(1-x)^2 +
        (56500/27)*x^5*(1-x) +
        (8000/9)*x^6) *
      (3/5-z)^4 := by positivity
  have h1 : 0 ≤ ((32000/9)*(1-x)^6 +
        (2698400/81)*x*(1-x)^5 +
        (2111170/27)*x^2*(1-x)^4 +
        (1923790/27)*x^3*(1-x)^3 +
        (4784095/162)*x^4*(1-x)^2 +
        (294100/27)*x^5*(1-x) +
        (13600/3)*x^6) *
      z*(3/5-z)^3 := by positivity
  have h2 : 0 ≤ ((16000/3)*(1-x)^6 +
        (1324000/27)*x*(1-x)^5 +
        (1161170/9)*x^2*(1-x)^4 +
        (1453190/9)*x^3*(1-x)^3 +
        (6800945/54)*x^4*(1-x)^2 +
        (613100/9)*x^5*(1-x) +
        (56300/3)*x^6) *
      z^2*(3/5-z)^2 := by positivity
  have h3 : 0 ≤ ((32000/9)*(1-x)^6 +
        (2921600/81)*x*(1-x)^5 +
        (3033010/27)*x^2*(1-x)^4 +
        (4770520/27)*x^3*(1-x)^3 +
        (26785585/162)*x^4*(1-x)^2 +
        (2426950/27)*x^5*(1-x) +
        (194750/9)*x^6) *
      z^3*(3/5-z) := by positivity
  have h4 : 0 ≤ ((8000/9)*(1-x)^6 +
        (879800/81)*x*(1-x)^5 +
        (1030420/27)*x^2*(1-x)^4 +
        (1770310/27)*x^3*(1-x)^3 +
        (5109965/81)*x^4*(1-x)^2 +
        (890860/27)*x^5*(1-x) +
        (21980/3)*x^6) *
      z^4 := by positivity
  unfold block5
  linarith only [h0,h1,h2,h3,h4]

theorem ramp_box {m z x : ℝ} (hm : m ∈ Icc (0:ℝ) (1/3))
    (hz : z ∈ Icc (0:ℝ) (3/5)) (hx : x ∈ Icc (0:ℝ) 1) :
    (1+m-2*m*x*z)*((6+m)*(1+m)^2-5*x*z^2*(1+m+(1-z)*x)) ≤
      2*(1+m)*(1+m+(1-z)*x)*rampSource m x := by
  have hm₀ := hm.1
  have hm₁ := sub_nonneg.mpr hm.2
  have h0 := mul_nonneg (block0_pos hz hx) (show 0 ≤ m^0*(1/3-m)^5 by positivity)
  have h1 := mul_nonneg (block1_pos hz hx) (show 0 ≤ m^1*(1/3-m)^4 by positivity)
  have h2 := mul_nonneg (block2_pos hz hx) (show 0 ≤ m^2*(1/3-m)^3 by positivity)
  have h3 := mul_nonneg (block3_pos hz hx) (show 0 ≤ m^3*(1/3-m)^2 by positivity)
  have h4 := mul_nonneg (block4_pos hz hx) (show 0 ≤ m^4*(1/3-m)^1 by positivity)
  have h5 := mul_nonneg (block5_pos hz hx) (show 0 ≤ m^5*(1/3-m)^0 by positivity)
  unfold block0 at h0
  unfold block1 at h1
  unfold block2 at h2
  unfold block3 at h3
  unfold block4 at h4
  unfold block5 at h5
  unfold rampSource rampFactor rampB rampA rampC
  linarith only [h0,h1,h2,h3,h4,h5]

#print axioms ramp_box
#print axioms ramp_range

end
end Landau.Sharp
