module
public import Sharp.AxisExcess28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Small

theorem hotCost_uniform_bound {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) :
    2*hotCost L c ≤ 2+(Real.sqrt 7-2)/4 := by
  let r : ℝ := c/L
  let k : ℝ := (Real.sqrt 7-2)/4
  let A : ℝ := 2+2*k
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg hc hL.le
  have hk0 : 0 ≤ k := by
    dsimp [k]
    have hsquare := Real.sq_sqrt (by norm_num : 0 ≤ (7:ℝ))
    have hsqrt0 := Real.sqrt_nonneg (7:ℝ)
    nlinarith
  have hA : 0 < A := by dsimp [A]; linarith
  have hAk : A*k=3/8 := by
    dsimp [A,k]
    have hs : (Real.sqrt 7)^2=7 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hq0 : 0 ≤ r*(3+2*r)/(8*(1+r)) := by positivity
  have hq_le : r*(3+2*r)/(8*(1+r)) ≤ 3*r/8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8*(1+r))).2
    have hmul : r*(3+2*r) ≤ (3*r/8)*(8*(1+r)) := by nlinarith
    nlinarith
  have hroot : Real.sqrt (3*r/8)=Real.sqrt (3/8)*Real.sqrt r := by
    rw [show 3*r/8=(3/8)*r by ring,Real.sqrt_mul (by norm_num)]
  have hx0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hx2 : (Real.sqrt r)^2=r := Real.sq_sqrt hr0
  have hcompEq :
      A*(A*(Real.sqrt r)^2-2*Real.sqrt (3/8)*Real.sqrt r+k) =
        (A*Real.sqrt r-Real.sqrt (3/8))^2 := by
    calc
      A*(A*(Real.sqrt r)^2-2*Real.sqrt (3/8)*Real.sqrt r+k) =
          A*(A*(Real.sqrt r)^2-2*Real.sqrt (3/8)*Real.sqrt r)+A*k := by ring
      _ = (A*Real.sqrt r-Real.sqrt (3/8))^2 := by
        rw [hAk]
        nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3/8:ℝ))]
  have hcomp : 0 ≤ A*(Real.sqrt r)^2-
      2*Real.sqrt (3/8)*Real.sqrt r+k := by
    have heq : A*(Real.sqrt r)^2-2*Real.sqrt (3/8)*Real.sqrt r+k =
        (A*Real.sqrt r-Real.sqrt (3/8))^2/A := by
      rw [← hcompEq]
      field_simp [hA.ne']
    rw [heq]
    positivity
  have hquad : 2*(Real.sqrt (3/8)*Real.sqrt r-r) ≤ k*(1+2*r) := by
    dsimp [A] at hcomp
    nlinarith [hcomp,hx2]
  have hexcess : 2*(Real.sqrt (3*r/8)-r) ≤ k*(1+2*r) := by
    rw [hroot]
    exact hquad
  have hsqrt : Real.sqrt (r*(3+2*r)/(8*(1+r))) ≤ Real.sqrt (3*r/8) :=
    Real.sqrt_le_sqrt hq_le
  have hden : 0 < 1+2*r := by linarith
  have hfrac :
      2*(1+r+Real.sqrt (r*(3+2*r)/(8*(1+r))))/(1+2*r) ≤ 2+k := by
    rw [div_le_iff₀ hden]
    have hstep : 2*(Real.sqrt (r*(3+2*r)/(8*(1+r)))-r) ≤ k*(1+2*r) := by
      nlinarith [hsqrt,hexcess]
    nlinarith
  rw [hotCost_formula hL hc]
  exact hfrac

theorem hotCost_le_two_of_threshold {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c)
    (hthr : 8*(c/L)^2+6*(c/L) ≥ 3) :
    2*hotCost L c ≤ 2 := by
  let r : ℝ := c/L
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg hc hL.le
  have hden : 0 < 8*(1+r) := by linarith
  have hqle : r*(3+2*r)/(8*(1+r)) ≤ r^2 := by
    apply (div_le_iff₀ hden).2
    have hp : 0 ≤ 8*r^2+6*r-3 := by dsimp [r] at hthr ⊢; linarith
    have hm := mul_nonneg hr0 hp
    nlinarith
  have hroot : Real.sqrt (r*(3+2*r)/(8*(1+r))) ≤ r := by
    calc
      Real.sqrt (r*(3+2*r)/(8*(1+r)) ) ≤ Real.sqrt (r^2) :=
        Real.sqrt_le_sqrt hqle
      _ = r := by rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hr0]
  have hden' : 0 < 1+2*r := by linarith
  have hfrac :
      2*(1+r+Real.sqrt (r*(3+2*r)/(8*(1+r))))/(1+2*r) ≤ 2 := by
    rw [div_le_iff₀ hden']
    nlinarith
  rw [hotCost_formula hL hc]
  exact hfrac

theorem hotCost_le_two_of_zero {L c : ℝ} (hL : 0 < L) (hc : c = 0) :
    2*hotCost L c ≤ 2 := by
  subst c
  rw [hotCost_formula hL (by norm_num)]
  norm_num

theorem hotCost_le_two_of_small_or_threshold {L c : ℝ}
    (hL : 0 < L) (hc : 0 ≤ c)
    (h : c=0 ∨ 8*(c/L)^2+6*(c/L) ≥ 3) :
    2*hotCost L c ≤ 2 := by
  rcases h with hzero|hthr
  · exact hotCost_le_two_of_zero hL hzero
  · exact hotCost_le_two_of_threshold hL hc hthr

theorem hotCost_lt_two_of_strict_threshold {L c : ℝ} (hL : 0 < L)
    (hc : 0 ≤ c) (hthr : 8*(c/L)^2+6*(c/L) > 3) :
    2*hotCost L c < 2 := by
  let r : ℝ := c/L
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg hc hL.le
  have hrpos : 0 < r := by dsimp [r] at hthr ⊢; nlinarith
  have hden : 0 < 8*(1+r) := by linarith
  have hq_lt : r*(3+2*r)/(8*(1+r)) < r^2 := by
    apply (div_lt_iff₀ hden).2
    have hp : 0 < 8*r^2+6*r-3 := by dsimp [r] at hthr ⊢; linarith
    have hm := mul_pos hrpos hp
    nlinarith
  have hq0 : 0 ≤ r*(3+2*r)/(8*(1+r)) := by positivity
  have hroot : Real.sqrt (r*(3+2*r)/(8*(1+r))) < r := by
    by_contra hnot
    have hrev : r ≤ Real.sqrt (r*(3+2*r)/(8*(1+r))) := le_of_not_gt hnot
    have hz := Real.sqrt_nonneg (r*(3+2*r)/(8*(1+r)))
    have hmul := mul_nonneg (sub_nonneg.mpr hrev) (add_nonneg hz hr0)
    have hsquare := Real.sq_sqrt hq0
    nlinarith
  have hden' : 0 < 1+2*r := by linarith
  have hfrac :
      2*(1+r+Real.sqrt (r*(3+2*r)/(8*(1+r))))/(1+2*r) < 2 := by
    rw [div_lt_iff₀ hden']
    nlinarith
  rw [hotCost_formula hL hc]
  exact hfrac

#print axioms hotCost_uniform_bound
#print axioms hotCost_le_two_of_small_or_threshold
#print axioms hotCost_lt_two_of_strict_threshold

end Small
end
end Landau.Sharp
