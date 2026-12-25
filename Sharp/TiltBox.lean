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


private def tiltColumn0 (s : ℝ) :=
    (300) +
      (200)*s +
      (3279)*s^2 +
      (-1709)*s^3 +
      (105)*s^4 +
      (225)*s^5

private theorem tiltColumn0_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ tiltColumn0 s := by
  unfold tiltColumn0
  have hn := hs.1
  have hp := hs.2
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (300)*((1)-s)^6 +
      (2000)*(s-(0))*((1)-s)^5 +
      (8779)*(s-(0))^2*((1)-s)^4 +
      (19407)*(s-(0))^3*((1)-s)^3 +
      (21152)*(s-(0))^4*((1)-s)^2 +
      (11224)*(s-(0))^5*((1)-s) +
      (2400)*(s-(0))^6 := by positivity
  linarith only [hw]

private def tiltColumn1 (s : ℝ) :=
    (2650) +
      (300)*s +
      (16295/2)*s^2 +
      (-45341/10)*s^3 +
      (9461/10)*s^4 +
      (1041/2)*s^5 +
      (-90)*s^6

private theorem tiltColumn1_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ tiltColumn1 s := by
  unfold tiltColumn1
  have hn := hs.1
  have hp := hs.2
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (2650)*((1)-s)^6 +
      (16200)*(s-(0))*((1)-s)^5 +
      (98795/2)*(s-(0))^2*((1)-s)^4 +
      (840559/10)*(s-(0))^3*((1)-s)^3 +
      (394894/5)*(s-(0))^4*((1)-s)^2 +
      (194002/5)*(s-(0))^5*((1)-s) +
      (7940)*(s-(0))^6 := by positivity
  linarith only [hw]

private def tiltColumn2 (s : ℝ) :=
    (5825) +
      (-74)*s +
      (278883/50)*s^2 +
      (-187681/50)*s^3 +
      (72683/50)*s^4 +
      (3003/10)*s^5 +
      (-99)*s^6

private theorem tiltColumn2_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ tiltColumn2 s := by
  unfold tiltColumn2
  have hn := hs.1
  have hp := hs.2
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (5825)*((1)-s)^6 +
      (34876)*(s-(0))*((1)-s)^5 +
      (4629133/50)*(s-(0))^2*((1)-s)^4 +
      (6715851/50)*(s-(0))^3*((1)-s)^3 +
      (2757344/25)*(s-(0))^4*((1)-s)^2 +
      (244187/5)*(s-(0))^5*((1)-s) +
      (9230)*(s-(0))^6 := by positivity
  linarith only [hw]

private def tiltColumn3 (s : ℝ) :=
    (9735/2) +
      (-1309/10)*s +
      (-866/5)*s^2 +
      (-4587/5)*s^3 +
      (594)*s^4

private theorem tiltColumn3_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ tiltColumn3 s := by
  unfold tiltColumn3
  have hn := hs.1
  have hp := hs.2
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (9735/2)*((1)-s)^6 +
      (290741/10)*(s-(0))*((1)-s)^5 +
      (360924/5)*(s-(0))^2*((1)-s)^4 +
      (472154/5)*(s-(0))^3*((1)-s)^3 +
      (685061/10)*(s-(0))^4*((1)-s)^2 +
      (52587/2)*(s-(0))^5*((1)-s) +
      (4240)*(s-(0))^6 := by positivity
  linarith only [hw]

private def tiltColumn4 (s : ℝ) :=
    (2783/2) +
      (99/2)*s +
      (-891)*s^2

private theorem tiltColumn4_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ tiltColumn4 s := by
  unfold tiltColumn4
  have hn := hs.1
  have hp := hs.2
  have ha : 0 ≤ s-(0) := by linarith
  have hb : 0 ≤ (1)-s := by linarith
  have hw : 0 ≤ (2783/2)*((1)-s)^6 +
      (16797/2)*(s-(0))*((1)-s)^5 +
      (20229)*(s-(0))^2*((1)-s)^4 +
      (24761)*(s-(0))^3*((1)-s)^3 +
      (32043/2)*(s-(0))^4*((1)-s)^2 +
      (10065/2)*(s-(0))^5*((1)-s) +
      (550)*(s-(0))^6 := by positivity
  linarith only [hw]

theorem tilt_certificate {m s : ℝ} (hm : m ∈ Icc (0:ℝ) (1/10)) (hs : s ∈ Icc (0:ℝ) 1) :
    (2*tiltSlope m s+s*(3/20)*(1-10*m))*(1-s) ≤
      (1+m)*tiltBand m s*((1-m)/2-tiltSlope m s*s-4*m*tiltBand m s) := by
  have hm₁ := sub_nonneg.mpr hm.2
  have hm₀ := sub_nonneg.mpr hm.1
  have h0 := mul_nonneg (tiltColumn0_pos hs)
    (show 0 ≤ (m-(0))^0*((1/10)-m)^4 by positivity)
  have h1 := mul_nonneg (tiltColumn1_pos hs)
    (show 0 ≤ (m-(0))^1*((1/10)-m)^3 by positivity)
  have h2 := mul_nonneg (tiltColumn2_pos hs)
    (show 0 ≤ (m-(0))^2*((1/10)-m)^2 by positivity)
  have h3 := mul_nonneg (tiltColumn3_pos hs)
    (show 0 ≤ (m-(0))^3*((1/10)-m)^1 by positivity)
  have h4 := mul_nonneg (tiltColumn4_pos hs)
    (show 0 ≤ (m-(0))^4*((1/10)-m)^0 by positivity)
  unfold tiltColumn0 at h0
  unfold tiltColumn1 at h1
  unfold tiltColumn2 at h2
  unfold tiltColumn3 at h3
  unfold tiltColumn4 at h4
  unfold tiltBand flatBand tiltSlope
  linarith only [h0, h1, h2, h3, h4]

#print axioms tilt_certificate

end
end Landau.Sharp
