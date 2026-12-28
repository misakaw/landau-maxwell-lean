module
public import Sharp.Arc28Evaluate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}

open PlaneHeat

def latPower0 : Powers := [
  (23100,2),(-36960,3),(-161420,4),(322896,5),(398802,6),
  (-1057628,7),(-435027,8),(1861690,9),(-36083,10),(-1720980,11),
  (543345,12),(541090,13),(-466125,14),(498944,15),(85248,16),
  (-750472,17),(155892,18),(477080,19),(-169472,20),(-149520,21),
  (67130,22),(16940,23),(-5005,24),(-6930,25),(1155,26),
  (4620,27),(-1925,28),(-770,29),(385,30) ]

def latPower1 : Powers := [
  (4340,4),(-8736,5),(-21992,6),(45344,7),(64599,8),
  (-138078,9),(-22414,10),(94570,11),(-170558,12),(399050,13),
  (267960,14),(-1135954,15),(-96303,16),(1517376,17),(-193074,18),
  (-1250652,19),(336914,20),(626600,21),(-236602,22),(-166460,23),
  (72135,24),(23870,25),(-6160,26),(-11550,27),(3080,28),
  (5390,29),(-2310,30),(-770,31),(385,32) ]

def latPower (q y : ℝ) := (
  value q latPower0 +
  y*value q latPower1) / 18480

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 7000 in
theorem latPower_id (q y : ℝ) : sideForm q y (solution q) = latPower q y := by
  norm_num [sideForm,projLat,solution,powers,denominator,value,latPower,
    latPower0,latPower1,j₁,j₂,omega,amp,loss]
  ring

#print axioms latPower_id

end Arc

end
end Landau.Sharp
