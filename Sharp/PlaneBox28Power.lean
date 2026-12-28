module
public import Sharp.PlaneBox28Test
public import Sharp.PlaneCert28Floor
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBox

open PlaneMix PlaneAxis

variable {x y z p q w : ℝ}

def middlePower : List (List ℤ) := [
  [28800, -172800, 496800, -872640, 968400, -651600, 252000, -56160,
    7200, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0],
  [-100512, 723744, -2535744, 5581632, -8094122, 6226902, 1497913, -9644696,
    11378907, -7092372, 2468108, -440200, 31240, -800, 0, 0,
    0, 0, 0, 0, 0, 0, 0],
  [128736, -1144800, 4330368, -6861600, -6441090, 62569182, -182137731, 347384444,
    -483438205, 501932534, -387837020, 219444120, -88037279, 23627040, -3799459, 284400,
    -4440, 800, 0, 0, 0, 0, 0],
  [-71136, 809568, -3317184, 1367424, 40677186, -193791294, 505803419, -929088512,
    1348896209, -1664387384, 1785695904, -1621771804, 1183235856, -650722434, 243759783, -44515964,
    -9137203, 8947480, -2808034, 448920, -30800, 0, 0],
  [14112, -215712, 1025760, 785184, -27110374, 113859546, -156934065, -470292484,
    3123275121, -9100704522, 17911323792, -26382909684, 30349955223, -27839146254, 20556293196, -12241772700,
    5852253511, -2219708574, 654238524, -144756300, 22663575, -2242500, 105625] ]

set_option maxHeartbeats 5500000 in
theorem middlePower_identity (x y : ℝ) :
    3600 * margin (1-x) y (slope x) = evalRows x (y^2) middlePower := by
  norm_num [margin,term,room,det,band,width,fisherN,resN,factor,capP,capQ,slope,
    evalRows,evalRow,middlePower]
  ring

#print axioms middlePower_identity

def axialPower : List (List ℤ) := [
  [28800, -172800, 496800, -872640, 968400, -651600, 252000, -56160,
    7200, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0],
  [-92232, 317664, 1080546, -9685050, 30300427, -56319912, 70208584, -61318574,
    37819863, -16144968, 4523852, -745840, 56440, -800, 0, 0,
    0, 0, 0, 0, 0, 0, 0],
  [103896, -158400, -4973862, 38045814, -145979249, 369319328, -677739500, 944186976,
    -1021682361, 866632958, -575691379, 296433974, -115916414, 33262190, -6618051, 825320,
    -52040, 800, 0, 0, 0, 0, 0],
  [-46296, 55008, 3382566, -28337598, 118556641, -316384328, 578631800, -722664014,
    536245321, -3672012, -612836508, 976831894, -955935797, 679628568, -367370184, 152405102,
    -48005037, 11141340, -1798106, 180040, -8400, 0, 0],
  [5832, -41472, 13950, 849474, -3846219, 5576736, 14097740, -97076324,
    281359161, -549938762, 807813827, -932857164, 866213683, -654128254, 403395711, -202839620,
    82573571, -26848134, 6818819, -1305230, 177300, -15250, 625] ]

set_option maxHeartbeats 5500000 in
theorem axialPower_identity (x y : ℝ) :
    3600 * margin (1-x) y (axialSlope x) = evalRows x (y^2) axialPower := by
  norm_num [margin,term,room,det,band,width,fisherN,resN,factor,capP,capQ,axialSlope,
    evalRows,evalRow,axialPower]
  ring

#print axioms axialPower_identity

end PlaneBox

end
end Landau.Sharp
