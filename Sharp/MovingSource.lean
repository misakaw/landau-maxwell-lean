module
public import Sharp.RefinedWindow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

def startA (m : ℝ) := 167/100 + 41/100*m
def startC (m : ℝ) := 3/10+m/4
def startB (m : ℝ) := startA m-1+startC m
def startFactor (m x : ℝ) := startA m-startB m*x+startC m*x^2
def startSource (m x : ℝ) :=
  (1+m)*(2*startA m-3*startB m*x+4*startC m*x^2)+m*x*startFactor m x^2

theorem start_range {m x : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    x*startFactor m x ∈ Icc (0:ℝ) 1 := by
  have hc : 3/10 ≤ startC m := by unfold startC; linarith [hm.1]
  have ha : startA m ≤ 208/100 := by unfold startA; linarith [hm.2]
  have hl : 0 ≤ startA m-1-startC m*x := by
    have hb := mul_le_of_le_one_right (by linarith : 0 ≤ startC m) hx.2
    unfold startA startC at *
    linarith [hm.1]
  have hr : 0 ≤ 1-(startA m-1)*x+startC m*x^2 := by
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg x),
      mul_le_mul_of_nonneg_right ha hx.1, sq_nonneg (1-x), hx.2]
  unfold startFactor startB
  constructor
  · exact mul_nonneg hx.1 (by linarith only [mul_nonneg (sub_nonneg.mpr hx.2) hl])
  linarith only [mul_nonneg (sub_nonneg.mpr hx.2) hr]

private def coef0 (x : ℝ) := (3/500)*x^0 + (721/1000)*x^1 + (-183/100)*x^2 + (6/5)*x^3

private theorem coef0_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ coef0 x := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  unfold coef0
  rcases le_total x (1/2) with h|h
  · have hl : 0 ≤ x-(0) := by linarith
    have hr : 0 ≤ (1/2)-x := by linarith
    have hb : 0 ≤ (48/125)*(x-(0))^0*((1/2)-x)^6 +
        (3172/125)*(x-(0))^1*((1/2)-x)^5 +
        (2296/25)*(x-(0))^2*((1/2)-x)^4 +
        (3272/25)*(x-(0))^3*((1/2)-x)^3 +
        (448/5)*(x-(0))^4*((1/2)-x)^2 +
        (3668/125)*(x-(0))^5*((1/2)-x)^1 +
        (472/125)*(x-(0))^6*((1/2)-x)^0 := by positivity
    linarith only [hb]
  · have hl : 0 ≤ x-(1/2) := by linarith
    have hr : 0 ≤ (1)-x := by linarith
    have hb : 0 ≤ (472/125)*(x-(1/2))^0*((1)-x)^6 +
        (1996/125)*(x-(1/2))^1*((1)-x)^5 +
        (568/25)*(x-(1/2))^2*((1)-x)^4 +
        (408/25)*(x-(1/2))^3*((1)-x)^3 +
        (392/25)*(x-(1/2))^4*((1)-x)^2 +
        (2012/125)*(x-(1/2))^5*((1)-x)^1 +
        (776/125)*(x-(1/2))^6*((1)-x)^0 := by positivity
    linarith only [hb]

private def coef1 (x : ℝ) := (101/1000)*x^0 + (529851/100000)*x^1 + (-260423/25000)*x^2 + (550881/100000)*x^3 + (14191/10000)*x^4 + (-501/1000)*x^5 + (9/100)*x^6

private theorem coef1_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ coef1 x := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  unfold coef1
  · have hl : 0 ≤ x-(0) := by linarith
    have hr : 0 ≤ (1)-x := by linarith
    have hb : 0 ≤ (101/1000)*(x-(0))^0*((1)-x)^6 +
        (590451/100000)*(x-(0))^1*((1)-x)^5 +
        (1759063/100000)*(x-(0))^2*((1)-x)^4 +
        (1884623/100000)*(x-(0))^3*((1)-x)^3 +
        (994411/100000)*(x-(0))^4*((1)-x)^2 +
        (8589/2000)*(x-(0))^5*((1)-x)^1 +
        (2999/2000)*(x-(0))^6*((1)-x)^0 := by positivity
    linarith only [hb]

private def coef2 (x : ℝ) := (297/1000)*x^0 + (2389009/200000)*x^1 + (-2262919/100000)*x^2 + (1870949/200000)*x^3 + (58549/10000)*x^4 + (-4507/2000)*x^5 + (21/50)*x^6

private theorem coef2_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ coef2 x := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  unfold coef2
  · have hl : 0 ≤ x-(0) := by linarith
    have hr : 0 ≤ (1)-x := by linarith
    have hb : 0 ≤ (297/1000)*(x-(0))^0*((1)-x)^6 +
        (2745409/200000)*(x-(0))^1*((1)-x)^5 +
        (8310207/200000)*(x-(0))^2*((1)-x)^4 +
        (8845687/200000)*(x-(0))^3*((1)-x)^3 +
        (4409889/200000)*(x-(0))^4*((1)-x)^2 +
        (8511/1000)*(x-(0))^5*((1)-x)^1 +
        (2989/1000)*(x-(0))^6*((1)-x)^0 := by positivity
    linarith only [hb]

private def coef3 (x : ℝ) := (137/500)*x^0 + (553019/50000)*x^1 + (-2154661/100000)*x^2 + (690033/100000)*x^3 + (156803/20000)*x^4 + (-13141/4000)*x^5 + (253/400)*x^6

private theorem coef3_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ coef3 x := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  unfold coef3
  · have hl : 0 ≤ x-(0) := by linarith
    have hr : 0 ≤ (1)-x := by linarith
    have hb : 0 ≤ (137/500)*(x-(0))^0*((1)-x)^6 +
        (635219/50000)*(x-(0))^1*((1)-x)^5 +
        (3786529/100000)*(x-(0))^2*((1)-x)^4 +
        (3679769/100000)*(x-(0))^3*((1)-x)^3 +
        (174691/12500)*(x-(0))^4*((1)-x)^2 +
        (7711/2000)*(x-(0))^5*((1)-x)^1 +
        (3751/2000)*(x-(0))^6*((1)-x)^0 := by positivity
    linarith only [hb]

private def coef4 (x : ℝ) := (9/125)*x^0 + (92111/25000)*x^1 + (-46733/6250)*x^2 + (364473/200000)*x^3 + (68417/20000)*x^4 + (-12287/8000)*x^5 + (121/400)*x^6

private theorem coef4_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ coef4 x := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  unfold coef4
  rcases le_total x (1/2) with h|h
  · have hl : 0 ≤ x-(0) := by linarith
    have hr : 0 ≤ (1/2)-x := by linarith
    have hb : 0 ≤ (576/125)*(x-(0))^0*((1/2)-x)^6 +
        (454844/3125)*(x-(0))^1*((1/2)-x)^5 +
        (1684356/3125)*(x-(0))^2*((1/2)-x)^4 +
        (4036069/5000)*(x-(0))^3*((1/2)-x)^3 +
        (1836694/3125)*(x-(0))^4*((1/2)-x)^2 +
        (20664429/100000)*(x-(0))^5*((1/2)-x)^1 +
        (2836667/100000)*(x-(0))^6*((1/2)-x)^0 := by positivity
    linarith only [hb]
  · have hl : 0 ≤ x-(1/2) := by linarith
    have hr : 0 ≤ (1)-x := by linarith
    have hb : 0 ≤ (2836667/100000)*(x-(1/2))^0*((1)-x)^6 +
        (535023/4000)*(x-(1/2))^1*((1)-x)^5 +
        (11164969/50000)*(x-(1/2))^2*((1)-x)^4 +
        (4190461/25000)*(x-(1/2))^3*((1)-x)^3 +
        (974733/12500)*(x-(1/2))^4*((1)-x)^2 +
        (5808/125)*(x-(1/2))^5*((1)-x)^1 +
        (2312/125)*(x-(1/2))^6*((1)-x)^0 := by positivity
    linarith only [hb]


theorem start_source {m x : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (3+m/2)*x/(9/10-m/20+x) ≤ x*startSource m x/(1+m) := by
  have h₀ := hm.1
  have h₁ := sub_nonneg.mpr hm.2
  have hp : 0 < 9/10-m/20+x := by linarith [hm.2,hx.1]
  have b0 := mul_nonneg (coef0_pos hx) (show 0 ≤ m^0*(1-m)^4 by positivity)
  have b1 := mul_nonneg (coef1_pos hx) (show 0 ≤ m^1*(1-m)^3 by positivity)
  have b2 := mul_nonneg (coef2_pos hx) (show 0 ≤ m^2*(1-m)^2 by positivity)
  have b3 := mul_nonneg (coef3_pos hx) (show 0 ≤ m^3*(1-m)^1 by positivity)
  have b4 := mul_nonneg (coef4_pos hx) (show 0 ≤ m^4*(1-m)^0 by positivity)

  have h : (3+m/2)*(1+m) ≤ startSource m x*(9/10-m/20+x) := by
    unfold coef0 at b0
    unfold coef1 at b1
    unfold coef2 at b2
    unfold coef3 at b3
    unfold coef4 at b4
    unfold startSource startFactor startB startA startC
    linarith only [b0,b1,b2,b3,b4]
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h hx.1]

end
end Landau.Sharp
