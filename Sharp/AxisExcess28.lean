module
public import Sharp.SmallCharge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Small

def hotCost (L c : ℝ) :=
  charge (2*L+4*c) (2*L+2*c)
    (c+7*L/4+L/4*(L/(c+L))) (1/(L+2*c))

theorem hotCost_formula {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) :
    2*hotCost L c =
      2*(1+c/L+Real.sqrt ((c/L)*(3+2*(c/L))/(8*(1+c/L))))/
        (1+2*(c/L)) := by
  let r : ℝ := c/L
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg hc hL.le
  have hq1 : 0 < 1+r := by linarith
  have hq2 : 0 < 1+2*r := by linarith
  have hq : 0 ≤ r*(3+2*r)/(8*(1+r)) := by positivity
  have hc_eq : c=L*r := by
    dsimp [r]
    field_simp
  have hden : L+2*c=L*(1+2*r) := by rw [hc_eq]; ring
  have hC : 2*L+4*c=2*L*(1+2*r) := by rw [hc_eq]; ring
  have hH : 2*L+2*c=2*L*(1+r) := by rw [hc_eq]; ring
  have hI : 1/(L+2*c)-1/(2*L+4*c)=1/(2*L*(1+2*r)) := by
    rw [hden,hC]
    field_simp
    ring
  have hV : c+7*L/4+L/4*(L/(c+L)) -
      (2*L+2*c)^2/(2*L+4*c) =
      L*r*(3+2*r)/(4*(1+r)*(1+2*r)) := by
    rw [hC,hH,hc_eq]
    rw [show L*r+L=L*(1+r) by ring]
    field_simp
    ring
  have hrad :
      (1/(L+2*c)-1/(2*L+4*c)) *
          (c+7*L/4+L/4*(L/(c+L))-(2*L+2*c)^2/(2*L+4*c)) =
        (r*(3+2*r)/(8*(1+r)))/(1+2*r)^2 := by
    rw [hI,hV]
    field_simp
    ring
  have hI0 : 0 ≤ 1/(L+2*c)-1/(2*L+4*c) := by rw [hI]; positivity
  have hV0 : 0 ≤
      c+7*L/4+L/4*(L/(c+L))-(2*L+2*c)^2/(2*L+4*c) := by
    rw [hV]
    positivity
  have hsqrt :
      Real.sqrt (1/(L+2*c)-1/(2*L+4*c)) *
          Real.sqrt (c+7*L/4+L/4*(L/(c+L))-(2*L+2*c)^2/(2*L+4*c)) =
        Real.sqrt (r*(3+2*r)/(8*(1+r)))/(1+2*r) := by
    rw [← Real.sqrt_mul hI0,hrad,Real.sqrt_div hq,
      Real.sqrt_sq_eq_abs,abs_of_pos hq2]
  have hfrac : (2*L+2*c)/(2*L+4*c)=(1+r)/(1+2*r) := by
    rw [hH,hC]
    field_simp
  unfold hotCost charge
  rw [hfrac]
  change 2*((1+r)/(1+2*r)+
      Real.sqrt (1/(L+2*c)-1/(2*L+4*c))*
        Real.sqrt (c+7*L/4+L/4*(L/(c+L))-(2*L+2*c)^2/(2*L+4*c))) =
    2*(1+r+Real.sqrt (r*(3+2*r)/(8*(1+r))))/(1+2*r)
  rw [hsqrt]
  ring

#print axioms hotCost_formula

end Small
end
end Landau.Sharp
