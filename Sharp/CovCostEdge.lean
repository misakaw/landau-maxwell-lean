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

private def row0 (s : ℝ) := (-600) + (678)*s^1 + (5825/6)*s^2 + (-44215/24)*s^3 + (14125/12)*s^4 + (-2625/8)*s^5

private theorem row0_pos {s : ℝ} (hs : s ∈ Icc (13/16:ℝ) 1) : 0 ≤ row0 s := by
  unfold row0
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(13/16) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (379883/216)*(s-(13/16))^0*((1)-s)^5 +
      (28070278/81)*(s-(13/16))^1*((1)-s)^4 +
      (103270112/81)*(s-(13/16))^2*((1)-s)^3 +
      (15821312/9)*(s-(13/16))^3*((1)-s)^2 +
      (86474752/81)*(s-(13/16))^4*((1)-s)^1 +
      (19398656/81)*(s-(13/16))^5*((1)-s)^0 := by positivity
  linarith only [hw]

private def row1 (s : ℝ) := (-2025) + (29809/12)*s^1 + (73823/36)*s^2 + (-490955/144)*s^3 + (49535/48)*s^4 + (8375/16)*s^5 + (-73625/144)*s^6 + (3125/36)*s^7

private theorem row1_pos {s : ℝ} (hs : s ∈ Icc (13/16:ℝ) 1) : 0 ≤ row1 s := by
  unfold row1
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(13/16) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (28576512637/8748)*(s-(13/16))^0*((1)-s)^7 +
      (125879490371/2187)*(s-(13/16))^1*((1)-s)^6 +
      (585796163600/2187)*(s-(13/16))^2*((1)-s)^5 +
      (429828949760/729)*(s-(13/16))^3*((1)-s)^4 +
      (522479964160/729)*(s-(13/16))^4*((1)-s)^3 +
      (1085146923008/2187)*(s-(13/16))^5*((1)-s)^2 +
      (402208587776/2187)*(s-(13/16))^6*((1)-s)^1 +
      (62075699200/2187)*(s-(13/16))^7*((1)-s)^0 := by positivity
  linarith only [hw]

private def row2 (s : ℝ) := (-7075/3) + (114487/36)*s^1 + (68747/72)*s^2 + (-1078165/864)*s^3 + (-256445/216)*s^4 + (53625/32)*s^5 + (-368125/432)*s^6 + (15625/108)*s^7

private theorem row2_pos {s : ℝ} (hs : s ∈ Icc (13/16:ℝ) 1) : 0 ≤ row2 s := by
  unfold row2
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(13/16) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (164936809105/26244)*(s-(13/16))^0*((1)-s)^7 +
      (189108939509/2187)*(s-(13/16))^1*((1)-s)^6 +
      (824349239368/2187)*(s-(13/16))^2*((1)-s)^5 +
      (5293340416640/6561)*(s-(13/16))^3*((1)-s)^4 +
      (2115374233600/2187)*(s-(13/16))^4*((1)-s)^3 +
      (1454910177280/2187)*(s-(13/16))^5*((1)-s)^2 +
      (1614536507392/6561)*(s-(13/16))^6*((1)-s)^1 +
      (83181436928/2187)*(s-(13/16))^7*((1)-s)^0 := by positivity
  linarith only [hw]

private def row3 (s : ℝ) := (-34525/36) + (615109/432)*s^1 + (-63223/432)*s^2 + (452765/1728)*s^3 + (-1590785/1728)*s^4 + (415625/576)*s^5 + (-515375/1728)*s^6 + (21875/432)*s^7

private theorem row3_pos {s : ℝ} (hs : s ∈ Icc (13/16:ℝ) 1) : 0 ≤ row3 s := by
  unfold row3
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(13/16) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (285019027435/104976)*(s-(13/16))^0*((1)-s)^7 +
      (2892408344639/78732)*(s-(13/16))^1*((1)-s)^6 +
      (4312165868/27)*(s-(13/16))^2*((1)-s)^5 +
      (2245161225280/6561)*(s-(13/16))^3*((1)-s)^4 +
      (8097873863680/19683)*(s-(13/16))^4*((1)-s)^3 +
      (621346979840/2187)*(s-(13/16))^5*((1)-s)^2 +
      (231026458624/2187)*(s-(13/16))^6*((1)-s)^1 +
      (323414392832/19683)*(s-(13/16))^7*((1)-s)^0 := by positivity
  linarith only [hw]

theorem cv_cost_edge {m s : ℝ} (hm : m ∈ Icc (0:ℝ) (1/6))
    (hs : s ∈ Icc (13/16:ℝ) 1) :
    (1+m)^2*(3+m/2)*cvDen s ≤
      ((1+2*m)*(1+3*m)+(5/2)*s^2*((1+m)^2+(1-s)^2*(25/36)*(1+m)*(1-3*m)))*
        cvNum m 0 s := by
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
