module
public import Sharp.PlaneBudget28Price

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PlaneAxis

def hornerEval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c::cs, x => c+x*hornerEval cs x

def hornerFloor : List ℝ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c::cs, L, U => c+min (L*hornerFloor cs L U) (U*hornerFloor cs L U)

theorem hornerFloor_le_eval (cs : List ℝ) {L U x : ℝ}
    (hL : L ≤ x) (hU : x ≤ U) (hX : 0 ≤ x) :
    hornerFloor cs L U ≤ hornerEval cs x := by
  induction cs with
  | nil => simp [hornerFloor,hornerEval]
  | cons c cs ih =>
    simp only [hornerFloor,hornerEval]
    have hi := ih
    have hm : min (L*hornerFloor cs L U) (U*hornerFloor cs L U) ≤
        x*hornerFloor cs L U := by
      by_cases hq : 0 ≤ hornerFloor cs L U
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hL hq)
      · exact (min_le_right _ _).trans
          (mul_le_mul_of_nonpos_right hU (le_of_not_ge hq))
    calc
      c+min (L*hornerFloor cs L U) (U*hornerFloor cs L U) ≤
          c+x*hornerFloor cs L U := by nlinarith [hm]
      _ ≤ c+x*hornerEval cs x := by nlinarith [mul_le_mul_of_nonneg_left hi hX]

def gapPower : List ℝ :=
  [640,-5376,21824,-56512,103752,-142208,149512,-122136,77726,-38276,14334,-3952,757,-90,5]
def parPower : List ℝ :=
  [32,-784/3,3272/3,-26468/9,49856/9,-7592,69832/9,-53896/9,10484/3,-13723/9,4354/9,-317/3,128/9,-8/9]
def perpPower : List ℝ :=
  [64,-1408/3,5072/3,-35576/9,59792/9,-8402,73432/9,-55048/9,10556/3,-13741/9,4354/9,-317/3,128/9,-8/9]

def hornerA := (0:ℝ)
def hornerB := (11/100:ℝ)
def hornerC := (3/25:ℝ)

theorem gapFloor_left : 0 < hornerFloor gapPower hornerA hornerB := by
  norm_num [hornerFloor,gapPower,hornerA,hornerB]
theorem gapFloor_right : 0 < hornerFloor gapPower hornerB hornerC := by
  norm_num [hornerFloor,gapPower,hornerB,hornerC]
theorem parFloor_left : 0 < hornerFloor parPower hornerA hornerB := by
  norm_num [hornerFloor,parPower,hornerA,hornerB]
theorem parFloor_right : 0 < hornerFloor parPower hornerB hornerC := by
  norm_num [hornerFloor,parPower,hornerB,hornerC]
theorem perpFloor_left : 0 < hornerFloor perpPower hornerA hornerB := by
  norm_num [hornerFloor,perpPower,hornerA,hornerB]
theorem perpFloor_right : 0 < hornerFloor perpPower hornerB hornerC := by
  norm_num [hornerFloor,perpPower,hornerB,hornerC]

theorem linGapNum_horner_identity (x : ℝ) :
    linGapNum x = x^5*hornerEval gapPower x := by
  norm_num [linGapNum,linAnScaled,linDnScaled,linU,linR,linC,linE,linS,hornerEval,gapPower]; ring

theorem linParNum_horner_identity (x : ℝ) :
    linParNum x = x^3*hornerEval parPower x := by
  norm_num [linParNum,linBandMinus,linBandPlus,linB,linM,linU,linR,linC,linS,hornerEval,parPower]; ring

theorem linPerpNum_horner_identity (x : ℝ) :
    linPerpNum x = x^3*hornerEval perpPower x := by
  norm_num [linPerpNum,linBandMinus,linBandPlus,linB,linM,linU,linR,linE,linC,linS,hornerEval,perpPower]; ring

theorem positive_power_horner {x : ℝ} (hx : 0 < x) (hxmax : x ≤ 3/25) :
    0 < hornerEval gapPower x ∧ 0 < hornerEval parPower x ∧ 0 < hornerEval perpPower x := by
  have hgap : 0 < hornerEval gapPower x := by
    by_cases hleft : x ≤ hornerB
    · exact lt_of_lt_of_le gapFloor_left
        (hornerFloor_le_eval gapPower hx.le hleft hx.le)
    · have hlow : hornerB ≤ x := le_of_not_ge hleft
      exact lt_of_lt_of_le gapFloor_right
        (hornerFloor_le_eval gapPower hlow hxmax (le_of_lt hx))
  have hpar : 0 < hornerEval parPower x := by
    by_cases hleft : x ≤ hornerB
    · exact lt_of_lt_of_le parFloor_left
        (hornerFloor_le_eval parPower hx.le hleft hx.le)
    · have hlow : hornerB ≤ x := le_of_not_ge hleft
      exact lt_of_lt_of_le parFloor_right
        (hornerFloor_le_eval parPower hlow hxmax (le_of_lt hx))
  have hperp : 0 < hornerEval perpPower x := by
    by_cases hleft : x ≤ hornerB
    · exact lt_of_lt_of_le perpFloor_left
        (hornerFloor_le_eval perpPower hx.le hleft hx.le)
    · have hlow : hornerB ≤ x := le_of_not_ge hleft
      exact lt_of_lt_of_le perpFloor_right
        (hornerFloor_le_eval perpPower hlow hxmax (le_of_lt hx))
  exact ⟨hgap,hpar,hperp⟩

theorem rank_one_scalar_positive {x : ℝ} (hx : 0 < x) (hxmax : x ≤ 3/25) :
    0 < linGap x ∧ 0 < linHotExcess x ∧ 0 < linColdExcess x := by
  obtain ⟨hg,hp,hq⟩ := positive_power_horner hx hxmax
  have hgn : 0 < linGapNum x := by
    rw [linGapNum_horner_identity]
    exact mul_pos (pow_pos hx _) hg
  have hpn : 0 < linParNum x := by
    rw [linParNum_horner_identity]
    exact mul_pos (pow_pos hx _) hp
  have hqn : 0 < linPerpNum x := by
    rw [linPerpNum_horner_identity]
    exact mul_pos (pow_pos hx _) hq
  obtain ⟨hbm,hbp,hC,hE⟩ := rank_one_positive_denominators hx (by linarith)
  constructor
  · unfold linGap
    exact div_pos hgn (mul_pos hC hE)
  constructor
  · unfold linHotExcess
    exact div_pos hpn (mul_pos (mul_pos hbm hbp) hC)
  · unfold linColdExcess
    exact div_pos hqn (mul_pos (mul_pos hbm hbp) hE)

end PlaneAxis
end
end Landau.Sharp
