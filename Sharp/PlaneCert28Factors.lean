module
public import Sharp.PlaneBudget28Price
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

theorem linGapNum_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/5) :
    0 < linGapNum x := by
  have hp : 0 ≤ 1-5*x := by linarith
  have he : 1220703125 * linGapNum x =
      x^5 * (139583542896 + 245592652536*(1-5*x)^1 + 211492502631*(1-5*x)^2 +
        118201049676*(1-5*x)^3 + 47640676226*(1-5*x)^4 + 14545550708*(1-5*x)^5 +
        3447502803*(1-5*x)^6 + 641182288*(1-5*x)^7 + 93678748*(1-5*x)^8 +
        10668648*(1-5*x)^9 + 930021*(1-5*x)^10 + 60036*(1-5*x)^11 +
        2706*(1-5*x)^12 + 76*(1-5*x)^13 + 1*(1-5*x)^14) := by
    unfold linGapNum linAnScaled linDnScaled linS linC linE linR linU
    ring
  apply pos_of_mul_pos_right (a:=1220703125) _ (by norm_num)
  rw [he]
  positivity

theorem linParNum_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/5) :
    0 < linParNum x := by
  have hp : 0 ≤ 1-5*x := by linarith
  have he : 10986328125 * linParNum x =
      x^3 * (73552169232 + 107454640824*(1-5*x)^1 + 87827195241*(1-5*x)^2 +
        51399519363*(1-5*x)^3 + 22188071580*(1-5*x)^4 + 7091422716*(1-5*x)^5 +
        1696228582*(1-5*x)^6 + 306635098*(1-5*x)^7 + 41970504*(1-5*x)^8 +
        4306920*(1-5*x)^9 + 322677*(1-5*x)^10 + 16719*(1-5*x)^11 +
        536*(1-5*x)^12 + 8*(1-5*x)^13) := by
    unfold linParNum linBandMinus linBandPlus linB linM linS linC linR linU
    ring
  apply pos_of_mul_pos_right (a:=10986328125) _ (by norm_num)
  rw [he]
  positivity

theorem linPerpNum_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/5) :
    0 < linPerpNum x := by
  have hp : 0 ≤ 1-5*x := by linarith
  have he : 10986328125 * linPerpNum x =
      x^3 * (159632489232 + 239024560824*(1-5*x)^1 + 176483315241*(1-5*x)^2 +
        86164539363*(1-5*x)^3 + 30990622830*(1-5*x)^4 + 8593196466*(1-5*x)^5 +
        1869433582*(1-5*x)^6 + 319640098*(1-5*x)^7 + 42544254*(1-5*x)^8 +
        4318170*(1-5*x)^9 + 322677*(1-5*x)^10 + 16719*(1-5*x)^11 +
        536*(1-5*x)^12 + 8*(1-5*x)^13) := by
    unfold linPerpNum linBandMinus linBandPlus linB linM linS linE linR linU
    ring
  apply pos_of_mul_pos_right (a:=10986328125) _ (by norm_num)
  rw [he]
  positivity

theorem scalar_positive {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/5) :
    0 < linGap x ∧ 0 < linHotExcess x ∧ 0 < linColdExcess x := by
  obtain ⟨hm,hp,hC,hE⟩ := rank_one_positive_denominators hx (by linarith)
  exact ⟨div_pos (linGapNum_pos hx hu) (by positivity),
    div_pos (linParNum_pos hx hu) (by positivity),
    div_pos (linPerpNum_pos hx hu) (by positivity)⟩

#print axioms scalar_positive

end PlaneAxis

end
end Landau.Sharp
