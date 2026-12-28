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

def part3 : Powers := [
  (100776,10),(-201552,11),(3975960,12),(-8344896,13),
  (-9993046,14),(30997432,15),(2199866,16),(-40057556,17),
  (11413952,18),(21157444,19),(-13253526,20),(3782064,21),
  (7743450,22),(-19040736,23),(3233230,24),(12152932,25),
  (-4643144,26),(-1070916,27),(-4145724,28),(6372828,29),
  (-911658,30),(-2201892,31),(5790802,32),(-10102456,33),
  (-265616,34),(10523864,35),(-2919722,36),(-4564300,37),
  (2842710,38),(-1141140,39),(-570570,40),(2282280,41),
  (-869440,42),(-543400,43),(271700,44) ]

def component3 (q : ℝ) := value q part3/2567565

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 6000 in
theorem split3_id (q : ℝ) :
    split3 (loss q) (omega q) (2*j₁ q-1) (2*j₂ q-1) (solution q) = component3 q := by
  norm_num [split3,component3,part3,solution,powers,denominator,value,j₁,j₂,omega,loss]
  ring

def part4 : Powers := [
  (3190097112,8),(-8066111040,9),(-7388458104,10),(28231388640,11),
  (6592987707,12),(-47136336390,13),(6175616265,14),(36801631620,15),
  (-11973133575,16),(-12855364470,17),(-173620712973,18),(347130278400,19),
  (717107873416,20),(-1725062100000,21),(-843101339333,22),(3319329095130,23),
  (-95106302720,24),(-3062230850250,25),(842636767830,26),(1358689945470,27),
  (-534435554235,28),(-289818837000,29),(29516811030,30),(227430550620,31),
  (-92688611145,32),(-29936044890,33),(286495025925,34),(-557425321200,35),
  (129685850520,36),(301162655040,37),(-423379258504,38),(552196142160,39),
  (41555446673,40),(-640807874850,41),(206117482571,42),(229973129100,43),
  (-101258854125,44),(-27455420850,45),(13727710425,46),(169374645,54),
  (-338749290,55),(56458215,56),(225832860,57),(-94097025,58),
  (-37638810,59),(18819405,60) ]

def component4 (q : ℝ) := value q part4/205507902600

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 6000 in
theorem split4_id (q : ℝ) :
    split4 (loss q) (omega q) (2*j₁ q-1) (2*j₂ q-1) (solution q) = component4 q := by
  norm_num [split4,component4,part4,solution,powers,denominator,value,j₁,j₂,omega,loss]
  ring

#print axioms split4_id

end Arc

end
end Landau.Sharp
