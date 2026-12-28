module
public import Sharp.PlaneBudget28MarginEval
public import Sharp.PlaneBudget28MarginPower

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace PlaneAxis

def marginXPower1 : List ℝ := [
    (32505856:ℝ)/15,
    (-58342506496:ℝ)/1125,
    (693502738432:ℝ)/1125,
    (-16523261837312:ℝ)/3375,
    (33016410800128:ℝ)/1125,
    (-477490278596608:ℝ)/3375,
    (1919147688624128:ℝ)/3375,
    (-2191104047570944:ℝ)/1125,
    (19461602857455616:ℝ)/3375,
    (-10062081642079232:ℝ)/675,
    (114429067569562624:ℝ)/3375,
    (-230388765330797312:ℝ)/3375,
    (412672855437766144:ℝ)/3375,
    (-220116144087976448:ℝ)/1125,
    (947239761616388096:ℝ)/3375,
    (-48861345914004416:ℝ)/135,
    (473166321374285152:ℝ)/1125,
    (-297875804548030192:ℝ)/675,
    (1413359346660608192:ℝ)/3375,
    (-1799892962497216:ℝ)/5,
    (189497139817914896:ℝ)/675,
    (-671525250428731912:ℝ)/3375,
    (433404822928532576:ℝ)/3375,
    (-255329291759561864:ℝ)/3375,
    (137665102661337754:ℝ)/3375,
    (-2723786080556207:ℝ)/135,
    (247524269652340:ℝ)/27,
    (-12898720853680429:ℝ)/3375,
    (4907849140279976:ℝ)/3375,
    (-337255481337983:ℝ)/675,
    (514300272030691:ℝ)/3375,
    (-543353211949867:ℝ)/13500,
    (30032717186938:ℝ)/3375,
    (-5324606529082:ℝ)/3375,
    (742733799247:ℝ)/3375,
    (-422861499577:ℝ)/13500,
    (60973961929:ℝ)/6750,
    (-3897930427:ℝ)/1125,
    (110759089:ℝ)/108,
    (-2338703603:ℝ)/10800,
    (774905:ℝ)/24,
    (-786047:ℝ)/240,
    (9212:ℝ)/45,
    (-539:ℝ)/90]

theorem marginXBern1_identity (x : ℝ) :
    bernEvalRec marginCoeff1 ((25/3:ℝ)*x) = hornerEval marginXPower1 x := by
  norm_num [bernEvalRec,bernEvalAux,marginCoeff1,marginXPower1,hornerEval,Nat.choose]
  ring

end PlaneAxis
end
end Landau.Sharp
