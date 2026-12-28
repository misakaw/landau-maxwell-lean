module
public import Sharp.Arc28Split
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

def part0 : Powers := [
  (135,4),(-270,5),(-675,6),(1620,7),
  (1283,8),(-4186,9),(-1043,10),(6272,11),
  (37,12),(-6346,13),(803,14),(4740,15),
  (-1095,16),(-2550,17),(807,18),(936,19),
  (-272,20),(-392,21),(68,22),(256,23),
  (-88,24),(-80,25),(40,26) ]

def component0 (q : ℝ) := value q part0/30

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 6000 in
theorem split0_id (q : ℝ) :
    split0 (loss q) (omega q) (2*j₁ q-1) (2*j₂ q-1) (solution q) = component0 q := by
  norm_num [split0,component0,part0,solution,powers,denominator,value,j₁,j₂,omega,loss]
  ring

def part1 : Powers := [
  (8,6),(-16,7),(-280,8),(576,9),
  (1244,10),(-3064,11),(-1990,12),(7044,13),
  (728,14),(-8500,15),(1292,16),(5916,17),
  (-1400,18),(-3116,19),(616,20),(1884,21),
  (-560,22),(-764,23),(412,24),(-60,25),
  (-20,26),(100,27),(-50,28) ]

def component1 (q : ℝ) := value q part1/15

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 6000 in
theorem split1_id (q : ℝ) :
    split1 (loss q) (omega q) (2*j₁ q-1) (2*j₂ q-1) (solution q) = component1 q := by
  norm_num [split1,component1,part1,solution,powers,denominator,value,j₁,j₂,omega,loss]
  ring

def part2 : Powers := [
  (28152,4),(-44352,5),(-62712,6),(110880,7),
  (-63243,8),(131670,9),(237357,10),(-720720,11),
  (-93570,12),(964164,13),(-1740306,14),(2481168,15),
  (6032477,16),(-14418106,17),(-5303595,18),(24747232,19),
  (-5004164,20),(-14422968,21),(10269644,22),(-6313024,23),
  (-2873233,24),(12122418,25),(-3331977,26),(-5466384,27),
  (2319438,28),(827508,29),(-414018,30),(528,31),
  (-14289,32),(28050,33),(7927,34),(-43904,35),
  (10512,36),(22880,37),(-11440,38),(3520,40),
  (-7040,41),(3520,42) ]

def component2 (q : ℝ) := value q part2/83160

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 6000 in
theorem split2_id (q : ℝ) :
    split2 (loss q) (omega q) (2*j₁ q-1) (2*j₂ q-1) (solution q) = component2 q := by
  norm_num [split2,component2,part2,solution,powers,denominator,value,j₁,j₂,omega,loss]
  ring

#print axioms split2_id

end Arc

end
end Landau.Sharp
