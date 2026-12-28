module
public import Sharp.Arc28Quartic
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

set_option maxRecDepth 8000
set_option maxHeartbeats 36000000

def residual2 : Powers := [
  (-78555618180,4),(-647720578440,5),(-2486556657000,6),(-6004092786120,7),
  (-10693864593609,8),(-16252068263568,9),(-24401705719038,10),(-39421509748032,11),
  (-65931831144100,12),(-104091443401952,13),(-146063437728458,14),(-175518341831944,15),
  (-173114259354968,16),(-133130492829880,17),(-74065432727608,18),(-24176184684968,19),
  (-1002958780056,20),(-5228372832048,21),(-25112343628388,22),(-46862409552560,23),
  (-63071164235686,24),(-71505660740192,25),(-70813331739958,26),(-60331115598128,27),
  (-41724524206544,28),(-19384551471888,29),(735555819814,30),(13644950762952,31),
  (17465326684020,32),(13695817889736,33),(6160505834940,34),(-868117525704,35),
  (-4552362094192,36),(-4524469344120,37),(-2630693529420,38),(-977019865800,39),
  (-211030352445,40),(47575455840,41),(138510820800,42),(159588554400,43),
  (141220815120,44),(105388668000,45),(66846526560,46),(34326594720,47),
  (11743308720,48),(-602220960,49),(-4817767680,50),(-4215546720,51),
  (-2107773360,52),(-602220960,53),(-75277620,54) ]

def reduced2 (q : ℝ) := value q residual2/137005268400

theorem reduced2_id (q : ℝ) :
    diff2 q = (1-q)^10*reduced2 q := by
  norm_num [diff2,b0,b1,b2,d0,d1,d2,rateFactor,axPower0,axPower1,latPower0,latPower1,
    component2,part2,component3,part3,component4,part4,
    reduced2,residual2,value,radius,loss,omega]
  ring

#print axioms reduced2_id

end Arc

end
end Landau.Sharp
