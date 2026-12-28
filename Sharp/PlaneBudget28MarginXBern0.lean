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

def marginXPower0 : List ℝ := [
    (32505856:ℝ)/15,
    (-2327314432:ℝ)/45,
    (27583053824:ℝ)/45,
    (-655232466944:ℝ)/135,
    (3916929302528:ℝ)/135,
    (-18838764388352:ℝ)/135,
    (75588633001984:ℝ)/135,
    (-51725850099712:ℝ)/27,
    (255129951506432:ℝ)/45,
    (-659596903389184:ℝ)/45,
    (33355535799296:ℝ)/1,
    (-9073981190946304:ℝ)/135,
    (16271640734949376:ℝ)/135,
    (-26072437947956992:ℝ)/135,
    (37456524602475776:ℝ)/135,
    (-48383032406905088:ℝ)/135,
    (56323507727047936:ℝ)/135,
    (-59204931505072096:ℝ)/135,
    (18762593930753344:ℝ)/45,
    (-9694692099748768:ℝ)/27,
    (37867189287436096:ℝ)/135,
    (-1791808991014096:ℝ)/9,
    (17364953851146848:ℝ)/135,
    (-3411744284226472:ℝ)/45,
    (204348231571312:ℝ)/5,
    (-545308465618030:ℝ)/27,
    (1236937521701672:ℝ)/135,
    (-514742968161232:ℝ)/135,
    (65197739410192:ℝ)/45,
    (-67203846834773:ℝ)/135,
    (4109167581385:ℝ)/27,
    (-10918741586219:ℝ)/270,
    (1220538505664:ℝ)/135,
    (-24464256142:ℝ)/15,
    (31169172076:ℝ)/135,
    (-464880661:ℝ)/15,
    (211883122:ℝ)/27,
    (-1595107669:ℝ)/540,
    (95975737:ℝ)/108,
    (-41163991:ℝ)/216,
    (258736:ℝ)/9,
    (-211807:ℝ)/72,
    (1666:ℝ)/9,
    (-49:ℝ)/9]

theorem marginXBern0_identity (x : ℝ) :
    bernEvalRec marginCoeff0 ((25/3:ℝ)*x) = hornerEval marginXPower0 x := by
  norm_num [bernEvalRec,bernEvalAux,marginCoeff0,marginXPower0,hornerEval,Nat.choose]
  ring

end PlaneAxis
end
end Landau.Sharp
