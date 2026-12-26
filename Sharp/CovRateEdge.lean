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

private def row0 (s : ℝ) := (4400)*s^3 + (-17579)*s^4 + (23179)*s^5 + (-10000)*s^6

private theorem row0_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ row0 s := by
  unfold row0
  obtain ⟨hl, hu⟩ := hs
  rcases le_total s (1/2) with h2 | h2
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (35200)*(s-(0))^3*((1/2)-s)^3 +
        (35284)*(s-(0))^4*((1/2)-s)^2 +
        (11326)*(s-(0))^5*((1/2)-s)^1 +
        (1242)*(s-(0))^6*((1/2)-s)^0 := by positivity
    linarith only [hw]
  · rcases le_total s (3/4) with h4 | h4
    · have ha : 0 ≤ s-(1/2) := by linarith
      have hb : 0 ≤ (3/4)-s := by linarith
      have hw : 0 ≤ (79488)*(s-(1/2))^0*((3/4)-s)^6 +
          (352960)*(s-(1/2))^1*((3/4)-s)^5 +
          (529024)*(s-(1/2))^2*((3/4)-s)^4 +
          (316384)*(s-(1/2))^3*((3/4)-s)^3 +
          (158184)*(s-(1/2))^4*((3/4)-s)^2 +
          (168156)*(s-(1/2))^5*((3/4)-s)^1 +
          (60804)*(s-(1/2))^6*((3/4)-s)^0 := by positivity
      linarith only [hw]
    · have ha : 0 ≤ s-(3/4) := by linarith
      have hb : 0 ≤ (1)-s := by linarith
      have hw : 0 ≤ (60804)*(s-(3/4))^0*((1)-s)^6 +
          (561492)*(s-(3/4))^1*((1)-s)^5 +
          (2124864)*(s-(3/4))^2*((1)-s)^4 +
          (3951488)*(s-(3/4))^3*((1)-s)^3 +
          (3567616)*(s-(3/4))^4*((1)-s)^2 +
          (1250304)*(s-(3/4))^5*((1)-s)^1 := by positivity
      linarith only [hw]

private def row1 (s : ℝ) := (90000)*s^1 + (-398400)*s^2 + (799621)*s^3 + (-1906737/2)*s^4 + (696415)*s^5 + (-274121)*s^6 + (79707/2)*s^7

private theorem row1_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ row1 s := by
  unfold row1
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (90000)*(s-(0))^1*((1)-s)^6 +
      (141600)*(s-(0))^2*((1)-s)^5 +
      (157621)*(s-(0))^3*((1)-s)^4 +
      (122231/2)*(s-(0))^4*((1)-s)^3 +
      (71/2)*(s-(0))^5*((1)-s)^2 +
      (10175/2)*(s-(0))^6*((1)-s)^1 := by positivity
  linarith only [hw]

private def row2 (s : ℝ) := (270000)*s^1 + (-1190200)*s^2 + (2351163)*s^3 + (-8083741/3)*s^4 + (3660235/2)*s^5 + (-616806)*s^6 + (57757/3)*s^7 + (73407/2)*s^8 + (-5650)*s^9

private theorem row2_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ row2 s := by
  unfold row2
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (270000)*(s-(0))^1*((1)-s)^8 +
      (969800)*(s-(0))^2*((1)-s)^7 +
      (1579763)*(s-(0))^3*((1)-s)^6 +
      (4614593/3)*(s-(0))^4*((1)-s)^5 +
      (5205965/6)*(s-(0))^5*((1)-s)^4 +
      (732362/3)*(s-(0))^6*((1)-s)^3 +
      (36981)*(s-(0))^7*((1)-s)^2 +
      (15873/2)*(s-(0))^8*((1)-s)^1 := by positivity
  linarith only [hw]

private def row3 (s : ℝ) := (270000)*s^1 + (-1186450)*s^2 + (6976664/3)*s^3 + (-62459815/24)*s^4 + (39827851/24)*s^5 + (-3588685/8)*s^6 + (-854177/12)*s^7 + (345085/6)*s^8 + (-24679/24)*s^9 + (-9725/3)*s^10 + (1250/3)*s^11

private theorem row3_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ row3 s := by
  unfold row3
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (270000)*(s-(0))^1*((1)-s)^10 +
      (1513550)*(s-(0))^2*((1)-s)^9 +
      (11392514/3)*(s-(0))^3*((1)-s)^8 +
      (136553881/24)*(s-(0))^4*((1)-s)^7 +
      (67149341/12)*(s-(0))^5*((1)-s)^6 +
      (10903201/3)*(s-(0))^6*((1)-s)^5 +
      (35692651/24)*(s-(0))^7*((1)-s)^4 +
      (8612141/24)*(s-(0))^8*((1)-s)^3 +
      (415751/8)*(s-(0))^9*((1)-s)^2 +
      (10989/2)*(s-(0))^10*((1)-s)^1 := by positivity
  linarith only [hw]

private def row4 (s : ℝ) := (90000)*s^1 + (-395275)*s^2 + (4632401/6)*s^3 + (-122073331/144)*s^4 + (18246103/36)*s^5 + (-1603579/16)*s^6 + (-6625435/144)*s^7 + (1234247/72)*s^8 + (311549/48)*s^9 + (-68075/18)*s^10 + (4375/9)*s^11

private theorem row4_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ row4 s := by
  unfold row4
  obtain ⟨hl, hu⟩ := hs
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (90000)*(s-(0))^1*((1)-s)^10 +
      (504725)*(s-(0))^2*((1)-s)^9 +
      (7587551/6)*(s-(0))^3*((1)-s)^8 +
      (273442061/144)*(s-(0))^4*((1)-s)^7 +
      (90599389/48)*(s-(0))^5*((1)-s)^6 +
      (9996203/8)*(s-(0))^6*((1)-s)^5 +
      (8397465/16)*(s-(0))^7*((1)-s)^4 +
      (6222281/48)*(s-(0))^8*((1)-s)^3 +
      (142195/8)*(s-(0))^9*((1)-s)^2 +
      (2849/2)*(s-(0))^10*((1)-s)^1 := by positivity
  linarith only [hw]

theorem cv_rate_edge {m s : ℝ} (hm : m ∈ Icc (0:ℝ) (1/6))
    (hs : s ∈ Icc (0:ℝ) 1) :
    (1-s)*cvMotion m 0 s - m*s^2*cvNum m 0 s*cvDen s +
      (1+m)*(s*cvNum m 0 s)^2*cvMean m s ≤
      (1-(1-0)*(1-s)^2)*cvDen s^2 := by
  have hm₀ := hm.1
  have hm₁ : 0 ≤ 1-6*m := by linarith [hm.2]
  have h0 := row0_pos hs
  have h1 := row1_pos hs
  have h2 := row2_pos hs
  have h3 := row3_pos hs
  have h4 := row4_pos hs
  have hw : 0 ≤ row0 s*(6*m)^0*(1-6*m)^4 +
      row1 s*(6*m)^1*(1-6*m)^3 +
      row2 s*(6*m)^2*(1-6*m)^2 +
      row3 s*(6*m)^3*(1-6*m)^1 +
      row4 s*(6*m)^4*(1-6*m)^0 := by positivity
  unfold row0 row1 row2 row3 row4 at hw
  unfold cvMotion cvMean cvChange cvNum cvDen
  linarith only [hw]

end
end Landau.Sharp
