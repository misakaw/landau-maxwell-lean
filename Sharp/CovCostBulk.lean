module
public import Sharp.CovClock
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 22000000

open Landau.Dynamics Landau.Velocity.Walk

private def row0 (s : ℝ) := (-450) + (467/2)*s^1 + (1314)*s^2 + (-7313/4)*s^3 + (2545/2)*s^4 + (-2445/4)*s^5 + (125)*s^6

private theorem row0_pos {s : ℝ} (hs : s ∈ Icc (13/16:ℝ) 1) : 0 ≤ row0 s := by
  unfold row0
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(13/16) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (3466235/243)*(s-(13/16))^0*((1)-s)^6 +
      (150850652/81)*(s-(13/16))^1*((1)-s)^5 +
      (8641856)*(s-(13/16))^2*((1)-s)^4 +
      (3929426944/243)*(s-(13/16))^3*((1)-s)^3 +
      (1220722688/81)*(s-(13/16))^4*((1)-s)^2 +
      (188219392/27)*(s-(13/16))^5*((1)-s)^1 +
      (310378496/243)*(s-(13/16))^6*((1)-s)^0 := by positivity
  linarith only [hw]

private def row1 (s : ℝ) := (-1450) + (4681/6)*s^1 + (12140/3)*s^2 + (-32581/6)*s^3 + (45365/12)*s^4 + (-3825/2)*s^5 + (1250/3)*s^6

private theorem row1_pos {s : ℝ} (hs : s ∈ Icc (13/16:ℝ) 1) : 0 ≤ row1 s := by
  unfold row1
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(13/16) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (552033566/729)*(s-(13/16))^0*((1)-s)^6 +
      (7812077528/729)*(s-(13/16))^1*((1)-s)^5 +
      (29747815744/729)*(s-(13/16))^2*((1)-s)^4 +
      (17255815168/243)*(s-(13/16))^3*((1)-s)^3 +
      (46658551808/729)*(s-(13/16))^4*((1)-s)^2 +
      (21258305536/729)*(s-(13/16))^5*((1)-s)^1 +
      (3879731200/729)*(s-(13/16))^6*((1)-s)^0 := by positivity
  linarith only [hw]

private def row2 (s : ℝ) := (-4900/3) + (9286/9)*s^1 + (35693/9)*s^2 + (-744947/144)*s^3 + (86965/24)*s^4 + (-31465/16)*s^5 + (16625/36)*s^6

private theorem row2_pos {s : ℝ} (hs : s ∈ Icc (13/16:ℝ) 1) : 0 ≤ row2 s := by
  unfold row2
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(13/16) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (12877379623/8748)*(s-(13/16))^0*((1)-s)^6 +
      (35370306377/2187)*(s-(13/16))^1*((1)-s)^5 +
      (125339874160/2187)*(s-(13/16))^2*((1)-s)^4 +
      (211570523392/2187)*(s-(13/16))^3*((1)-s)^3 +
      (188098113536/2187)*(s-(13/16))^4*((1)-s)^2 +
      (85312012288/2187)*(s-(13/16))^5*((1)-s)^1 +
      (5198839808/729)*(s-(13/16))^6*((1)-s)^0 := by positivity
  linarith only [hw]

private def row3 (s : ℝ) := (-23725/36) + (231061/432)*s^1 + (128537/108)*s^2 + (-37021/24)*s^3 + (158705/144)*s^4 + (-95305/144)*s^5 + (6125/36)*s^6

private theorem row3_pos {s : ℝ} (hs : s ∈ Icc (13/16:ℝ) 1) : 0 ≤ row3 s := by
  unfold row3
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(13/16) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (5790359419/8748)*(s-(13/16))^0*((1)-s)^6 +
      (45812852771/6561)*(s-(13/16))^1*((1)-s)^5 +
      (160514123008/6561)*(s-(13/16))^2*((1)-s)^4 +
      (270281047040/6561)*(s-(13/16))^3*((1)-s)^3 +
      (240763707392/6561)*(s-(13/16))^4*((1)-s)^2 +
      (109738983424/6561)*(s-(13/16))^5*((1)-s)^1 +
      (20213399552/6561)*(s-(13/16))^6*((1)-s)^0 := by positivity
  linarith only [hw]

theorem cv_cost_bulk {m s : ℝ} (hm : m ∈ Icc (0:ℝ) (1/6))
    (hs : s ∈ Icc (13/16:ℝ) 1) :
    (1+m)^2*(3+m/2)*cvDen s ≤
      ((1+2*m)*(1+3*m)+(5/2)*s^2*((1+m)^2+(1-s)^2*0*(1+m)*(1-3*m)))*
        cvNum m (1/6) s := by
  have hm₀ := hm.1
  have hm₁ : 0 ≤ 1-6*m := by linarith [hm.2]
  have h0 := row0_pos hs
  have h1 := row1_pos hs
  have h2 := row2_pos hs
  have h3 := row3_pos hs
  have hw : 0 ≤ row0 s*(6*m)^0*(1-6*m)^3 +
      row1 s*(6*m)^1*(1-6*m)^2 +
      row2 s*(6*m)^2*(1-6*m)^1 +
      row3 s*(6*m)^3*(1-6*m)^0 := by positivity
  unfold row0 row1 row2 row3 at hw
  unfold cvNum cvDen
  linarith only [hw]

end
end Landau.Sharp
