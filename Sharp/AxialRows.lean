module
public import Sharp.AxialGap
public import Sharp.CheckGAP2
public import Sharp.CheckGAP3
public import Sharp.CheckFP2
public import Sharp.CheckFP3
public import Sharp.CheckGQ2
public import Sharp.CheckGQ3
public import Sharp.CheckDELTA2
public import Sharp.CheckDELTA3
public import Sharp.AxialVariance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Axial

structure Row (q R T x P Q p g α : ℝ) : Prop where
  first : -4*P + 2*Q + F q R x < r x * p
  second : -2*n q*Q + 2*P/q + G q R x < r x * g
  margin : 0 < L q R x
  square : U q R T x*P/α + q^2*V q R T x*Q/(1-α) < L q R x ^ 2

theorem row2 {x : ℝ} (hx : 0 < x) (hb : x ≤ 9/50) :
    Row 1 (r x^8) (r x^6) x (P2 x) (Q2 x) (dP2 x) (dQ2 x) (1/4) := by
  obtain ⟨hC,hE,hs,ha,hb'⟩ := variance2_pos hx (by linarith)
  have hq : (0:ℝ) < 1 := by norm_num
  have hm : 0 < 1 + r x^8 := by positivity
  refine ⟨supP hC hE (fp2_pos hx hb), supQ hq hm hC hE (gq2_pos hx hb),
    ?_, delta_lt hq hs hC hE ha hb' (by norm_num) (by norm_num) (delta2_pos hx hb)⟩
  have hl := gap2_pos hx hb
  rw [gap_eq hs hC hE] at hl
  exact pos_of_mul_pos_left hl (by positivity)

theorem row3 {x : ℝ} (hx : 0 < x) (hb : x ≤ 13/50) :
    Row 2 (r x^6) (r x^5) x (P3 x) (Q3 x) (dP3 x) (dQ3 x) (1/6) := by
  obtain ⟨hC,hE,hs,ha,hb'⟩ := variance3_pos hx (by linarith)
  have hq : (0:ℝ) < 2 := by norm_num
  have hm : 0 < 2 + r x^6 := by positivity
  refine ⟨supP hC hE (fp3_pos hx hb), supQ hq hm hC hE (gq3_pos hx hb),
    ?_, delta_lt hq hs hC hE ha hb' (by norm_num) (by norm_num) (delta3_pos hx hb)⟩
  have hl := gap3_pos hx hb
  rw [gap_eq hs hC hE] at hl
  exact pos_of_mul_pos_left hl (by positivity)

end Axial

end
end Landau.Sharp
