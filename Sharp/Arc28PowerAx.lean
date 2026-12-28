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

def axPower0 : Powers := [
  (23100,2),(-36960,3),(-115780,4),(231504,5),(141234,6),
  (-464620,7),(42655,8),(359894,9),(-145857,10),(-60580,11),
  (18535,12),(-18810,13),(27225,14),(14976,15),(50096,16),
  (-128760,17),(-42040,18),(201776,19),(-31368,20),(-130760,21),
  (49910,22),(29260,23),(-18095,24),(6930,25),(-1155,26),
  (-4620,27),(1925,28),(770,29),(-385,30) ]

def axPower1 : Powers := [
  (-4340,4),(8736,5),(13256,6),(-29216,7),(-19231,8),
  (44046,9),(-17078,10),(9294,11),(101258,12),(-171130,13),
  (-75680,14),(229554,15),(-89861,16),(14376,17),(145266,18),
  (-307436,19),(-22222,20),(332536,21),(-81278,22),(-160020,23),
  (68005,24),(22330,25),(-16940,26),(11550,27),(-3080,28),
  (-5390,29),(2310,30),(770,31),(-385,32) ]

def axPower (q y : ℝ) := (
  value q axPower0 +
  y*value q axPower1) / 18480

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 7000 in
theorem axPower_id (q y : ℝ) : axisForm q y (solution q) = axPower q y := by
  norm_num [axisForm,projAx,solution,powers,denominator,value,axPower,
    axPower0,axPower1,j₁,j₂,omega,amp,loss]
  ring

#print axioms axPower_id

end Arc

end
end Landau.Sharp
