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


private def ridgeColumn0 (s : ℝ) :=
    (5) +
      (-3003/200)*s +
      (719/50)*s^2 +
      (-843/200)*s^3

private theorem ridgeColumn0_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ ridgeColumn0 s := by
  unfold ridgeColumn0
  have hn := hs.1
  have hp := hs.2
  rcases le_total s (1/2) with u0|u0
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (40)*((1/2)-s)^3 +
        (2997/50)*(s-(0))*((1/2)-s)^2 +
        (716/25)*(s-(0))^2*((1/2)-s) +
        (897/200)*(s-(0))^3 := by positivity
    linarith only [hw]
  rcases le_total s (3/4) with u1|u1
  · have ha : 0 ≤ s-(1/2) := by linarith
    have hb : 0 ≤ (3/4)-s := by linarith
    have hw : 0 ≤ (897/25)*((3/4)-s)^3 +
        (469/10)*(s-(1/2))*((3/4)-s)^2 +
        (1839/100)*(s-(1/2))^2*((3/4)-s) +
        (631/200)*(s-(1/2))^3 := by positivity
    linarith only [hw]
  have ha : 0 ≤ s-(3/4) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (631/200)*((1)-s)^3 +
      (27/50)*(s-(3/4))*((1)-s)^2 +
      (56/5)*(s-(3/4))^2*((1)-s) +
      (48/5)*(s-(3/4))^3 := by positivity
  linarith only [hw]

private def ridgeColumn1 (s : ℝ) :=
    (5) +
      (-3113/200)*s +
      (1531/100)*s^2 +
      (-901/200)*s^3

private theorem ridgeColumn1_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ ridgeColumn1 s := by
  unfold ridgeColumn1
  have hn := hs.1
  have hp := hs.2
  rcases le_total s (1/2) with u0|u0
  · have ha : 0 ≤ s-(0) := by linarith
    have hb : 0 ≤ (1/2)-s := by linarith
    have hw : 0 ≤ (40)*((1/2)-s)^3 +
        (2887/50)*(s-(0))*((1/2)-s)^2 +
        (261/10)*(s-(0))^2*((1/2)-s) +
        (771/200)*(s-(0))^3 := by positivity
    linarith only [hw]
  rcases le_total s (3/4) with u1|u1
  · have ha : 0 ≤ s-(1/2) := by linarith
    have hb : 0 ≤ (3/4)-s := by linarith
    have hw : 0 ≤ (771/25)*((3/4)-s)^3 +
        (1719/50)*(s-(1/2))*((3/4)-s)^2 +
        (209/20)*(s-(1/2))^2*((3/4)-s) +
        (481/200)*(s-(1/2))^3 := by positivity
    linarith only [hw]
  have ha : 0 ≤ s-(3/4) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (481/200)*((1)-s)^3 +
      (199/50)*(s-(3/4))*((1)-s)^2 +
      (536/25)*(s-(3/4))^2*((1)-s) +
      (384/25)*(s-(3/4))^3 := by positivity
  linarith only [hw]

theorem ridge_certificate {m s : ℝ} (hm : m ∈ Icc (0:ℝ) (1/5)) (hs : s ∈ Icc (0:ℝ) 1) :
    s*ridge m s ≤ 1 := by
  have hm₁ := sub_nonneg.mpr hm.2
  have hm₀ := sub_nonneg.mpr hm.1
  have h0 := mul_nonneg (ridgeColumn0_pos hs)
    (show 0 ≤ (m-(0))^0*((1/5)-m)^1 by positivity)
  have h1 := mul_nonneg (ridgeColumn1_pos hs)
    (show 0 ≤ (m-(0))^1*((1/5)-m)^0 by positivity)
  unfold ridgeColumn0 at h0
  unfold ridgeColumn1 at h1
  unfold ridge ridgeA ridgeB ridgeC
  linarith only [h0, h1]

#print axioms ridge_certificate

end
end Landau.Sharp
