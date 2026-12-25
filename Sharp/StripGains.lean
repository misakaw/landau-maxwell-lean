module
public import Sharp.StripCertificates
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000



def gain0 (s : ℝ) :=
    (573/6400)*s^0 +
    (-1489/3200)*s^1 +
    (9/10)*s^2 +
    (-1/2)*s^3 +
    (0)*s^4 +
    (0)*s^5

theorem gain0_pos {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) : 0 ≤ gain0 s := by
  unfold gain0
  by_cases h0 : 1/2 ≤ s
  · have hx : 0 ≤ s-(1/2) := by linarith
    have hy : 0 ≤ (1)-s := by linarith
    have hbern : 0 ≤ (31/50)*((1)-s)^5 +
        (811/200)*(s-(1/2))*((1)-s)^4 +
        (561/50)*(s-(1/2))^2*((1)-s)^3 +
        (1353/100)*(s-(1/2))^3*((1)-s)^2 +
        (163/25)*(s-(1/2))^4*((1)-s) +
        (31/40)*(s-(1/2))^5 := by positivity
    linarith only [hbern]
  have hx : 0 ≤ s-(0) := by linarith
  have hy : 0 ≤ (1/2)-s := by linarith
  have hbern : 0 ≤ (573/200)*((1/2)-s)^5 +
      (172/25)*(s-(0))*((1/2)-s)^4 +
      (607/100)*(s-(0))^2*((1/2)-s)^3 +
      (179/50)*(s-(0))^3*((1/2)-s)^2 +
      (429/200)*(s-(0))^4*((1/2)-s) +
      (31/50)*(s-(0))^5 := by positivity
  linarith only [hbern]

def gain1 (s : ℝ) :=
    (32114569/49152000)*s^0 +
    (-321989351/73728000)*s^1 +
    (1375339/153600)*s^2 +
    (-1905/512)*s^3 +
    (-25/16)*s^4 +
    (5/16)*s^5

theorem gain1_pos {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) : 0 ≤ gain1 s := by
  unfold gain1
  by_cases h0 : 1/2 ≤ s
  · have hx : 0 ≤ s-(1/2) := by linarith
    have hy : 0 ≤ (1)-s := by linarith
    have hbern : 0 ≤ (5723929/1152000)*((1)-s)^5 +
        (21834661/512000)*(s-(1/2))*((1)-s)^4 +
        (152357999/1152000)*(s-(1/2))^2*((1)-s)^3 +
        (383200727/2304000)*(s-(1/2))^3*((1)-s)^2 +
        (15369839/192000)*(s-(1/2))^4*((1)-s) +
        (7946089/921600)*(s-(1/2))^5 := by positivity
    linarith only [hbern]
  by_cases h1 : 1/4 ≤ s
  · have hx : 0 ≤ s-(1/4) := by linarith
    have hy : 0 ≤ (1/2)-s := by linarith
    have hbern : 0 ≤ (16883743/288000)*((1/2)-s)^5 +
        (2860477/24000)*(s-(1/4))*((1/2)-s)^4 +
        (36085573/144000)*(s-(1/4))^2*((1/2)-s)^3 +
        (38987881/72000)*(s-(1/4))^3*((1/2)-s)^2 +
        (48974597/96000)*(s-(1/4))^4*((1/2)-s) +
        (5723929/36000)*(s-(1/4))^5 := by positivity
    linarith only [hbern]
  have hx : 0 ≤ s-(0) := by linarith
  have hy : 0 ≤ (1/4)-s := by linarith
  have hbern : 0 ≤ (32114569/48000)*((1/4)-s)^5 +
      (641447719/288000)*(s-(0))*((1/4)-s)^4 +
      (100494677/36000)*(s-(0))^2*((1/4)-s)^3 +
      (78819179/48000)*(s-(0))^3*((1/4)-s)^2 +
      (67255853/144000)*(s-(0))^4*((1/4)-s) +
      (16883743/288000)*(s-(0))^5 := by positivity
  linarith only [hbern]

def gain2 (s : ℝ) :=
    (25906563/16384000)*s^0 +
    (-91785839/8192000)*s^1 +
    (3705971/153600)*s^2 +
    (-1059341/115200)*s^3 +
    (-1273/240)*s^4 +
    (13/16)*s^5

theorem gain2_pos {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) : 0 ≤ gain2 s := by
  unfold gain2
  by_cases h0 : 1/2 ≤ s
  · have hx : 0 ≤ s-(1/2) := by linarith
    have hy : 0 ≤ (1)-s := by linarith
    have hbern : 0 ≤ (20471449/1152000)*((1)-s)^5 +
        (676926029/4608000)*(s-(1/2))*((1)-s)^4 +
        (503484079/1152000)*(s-(1/2))^2*((1)-s)^3 +
        (1235761687/2304000)*(s-(1/2))^3*((1)-s)^2 +
        (146168717/576000)*(s-(1/2))^4*((1)-s) +
        (24093289/921600)*(s-(1/2))^5 := by positivity
    linarith only [hbern]
  by_cases h1 : 1/4 ≤ s
  · have hx : 0 ≤ s-(1/4) := by linarith
    have hy : 0 ≤ (1/2)-s := by linarith
    have hbern : 0 ≤ (36712063/288000)*((1/2)-s)^5 +
        (24132071/72000)*(s-(1/4))*((1/2)-s)^4 +
        (151132853/144000)*(s-(1/4))^2*((1/2)-s)^3 +
        (157568201/72000)*(s-(1/4))^3*((1/2)-s)^2 +
        (551360911/288000)*(s-(1/4))^4*((1/2)-s) +
        (20471449/36000)*(s-(1/4))^5 := by positivity
    linarith only [hbern]
  have hx : 0 ≤ s-(0) := by linarith
  have hy : 0 ≤ (1/4)-s := by linarith
  have hbern : 0 ≤ (25906563/16000)*((1/4)-s)^5 +
      (167279791/32000)*(s-(0))*((1/4)-s)^4 +
      (75150319/12000)*(s-(0))^2*((1/4)-s)^3 +
      (499260977/144000)*(s-(0))^3*((1/4)-s)^2 +
      (135296173/144000)*(s-(0))^4*((1/4)-s) +
      (36712063/288000)*(s-(0))^5 := by positivity
  linarith only [hbern]

def gain3 (s : ℝ) :=
    (556403/345600)*s^0 +
    (-5896993/518400)*s^1 +
    (4509161/172800)*s^2 +
    (-275519/28800)*s^3 +
    (-249/40)*s^4 +
    (7/10)*s^5

theorem gain3_pos {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) : 0 ≤ gain3 s := by
  unfold gain3
  by_cases h0 : 1/2 ≤ s
  · have hx : 0 ≤ s-(1/2) := by linarith
    have hy : 0 ≤ (1)-s := by linarith
    have hbern : 0 ≤ (457711/16200)*((1)-s)^5 +
        (1552883/7200)*(s-(1/2))*((1)-s)^4 +
        (19648429/32400)*(s-(1/2))^2*((1)-s)^3 +
        (47090221/64800)*(s-(1/2))^3*((1)-s)^2 +
        (1871623/5400)*(s-(1/2))^4*((1)-s) +
        (256637/6480)*(s-(1/2))^5 := by positivity
    linarith only [hbern]
  by_cases h1 : 1/4 ≤ s
  · have hx : 0 ≤ s-(1/4) := by linarith
    have hy : 0 ≤ (1/2)-s := by linarith
    have hbern : 0 ≤ (742931/3240)*((1/2)-s)^5 +
        (550381/540)*(s-(1/4))*((1/2)-s)^4 +
        (46208243/16200)*(s-(1/4))^2*((1/2)-s)^3 +
        (18180727/4050)*(s-(1/4))^3*((1/2)-s)^2 +
        (4495571/1350)*(s-(1/4))^4*((1/2)-s) +
        (1830844/2025)*(s-(1/4))^5 := by positivity
    linarith only [hbern]
  have hx : 0 ≤ s-(0) := by linarith
  have hy : 0 ≤ (1/4)-s := by linarith
  have hbern : 0 ≤ (1112806/675)*((1/4)-s)^5 +
      (10795097/2025)*(s-(0))*((1/4)-s)^4 +
      (10542463/1620)*(s-(0))^2*((1/4)-s)^3 +
      (20901001/5400)*(s-(0))^3*((1/4)-s)^2 +
      (515878/405)*(s-(0))^4*((1/4)-s) +
      (742931/3240)*(s-(0))^5 := by positivity
  linarith only [hbern]

def gain4 (s : ℝ) :=
    (16/27)*s^0 +
    (-26393/6480)*s^1 +
    (21781/2160)*s^2 +
    (-431/120)*s^3 +
    (-149/60)*s^4 +
    (1/5)*s^5

theorem gain4_pos {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) : 0 ≤ gain4 s := by
  unfold gain4
  by_cases h0 : 1/2 ≤ s
  · have hx : 0 ≤ s-(1/2) := by linarith
    have hy : 0 ≤ (1)-s := by linarith
    have hbern : 0 ≤ (12419/810)*((1)-s)^5 +
        (1663/15)*(s-(1/2))*((1)-s)^4 +
        (121466/405)*(s-(1/2))^2*((1)-s)^3 +
        (57613/162)*(s-(1/2))^3*((1)-s)^2 +
        (23539/135)*(s-(1/2))^4*((1)-s) +
        (1888/81)*(s-(1/2))^5 := by positivity
    linarith only [hbern]
  have hx : 0 ≤ s-(0) := by linarith
  have hy : 0 ≤ (1/2)-s := by linarith
  have hbern : 0 ≤ (512/27)*((1/2)-s)^5 +
      (12007/405)*(s-(0))*((1/2)-s)^4 +
      (7799/810)*(s-(0))^2*((1/2)-s)^3 +
      (394/15)*(s-(0))^3*((1/2)-s)^2 +
      (17194/405)*(s-(0))^4*((1/2)-s) +
      (12419/810)*(s-(0))^5 := by positivity
  linarith only [hbern]

end
end Landau.Sharp
