module
public import Sharp.PlaneTilt28Kernel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


variable {j : Fin 2} {v : Space 2}

/-- An elementary lower envelope retaining both velocity scales. -/
theorem width (hd : Sector p x y) : (1+p)*hotWidth p y ≤ 26/5 := by
  obtain ⟨hp,hq⟩ := hd.1.p_range
  have hy := hd.1.2.2.2.1
  have hx := hd.1.1
  have hu : y ≤ 3/5 := by linarith only [hd.2.2,hx]
  have ha : y*p^2 ≤ 3/5 :=
    (mul_le_of_le_one_right hy (by nlinarith only [hp,hq] : p^2 ≤ 1)).trans hu
  have hb : hotWidth p y ≤ 13/5 := by unfold hotWidth;linarith
  exact (mul_le_mul (by linarith : 1+p ≤ 2) hb hd.1.positive.1.le (by norm_num)).trans
    (by norm_num)

theorem min_cost (hd : Sector p x y) (j : Fin 2) (v : Space 2) :
    5/26*(r2 (Shift.off j v)/x) + 9/200*x*(2+r2 v) ≤ threshold j p x y v := by
  obtain ⟨hp,_⟩ := hd.1.p_range
  have h := hd.1.positive.1
  have hx := hd.1.1
  have hz := r2_nonneg (Shift.off j v)
  have hv := r2_nonneg v
  unfold threshold share
  apply add_le_add
  · rw [show r2 (Shift.off j v)/(x*((1+p)*hotWidth p y)) =
        (r2 (Shift.off j v)/x)/((1+p)*hotWidth p y) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (width hd)
      (div_nonneg hz hx.le)]
  · have he : 9/50 ≤ 21/100-x/4 := by linarith [hd.2.1]
    linarith only [mul_le_mul_of_nonneg_right he
       (show 0 ≤ x*(2+r2 v) by positivity)]

theorem bounds {z q V : ℝ} (hx : 0 < x) (hz : 0 ≤ z) (hv : 0 ≤ V)
    (hc : 5/26*z + 9/200*x*(2+V) < q) (hq : q^2 ≤ 2*z) :
    x^2/250 < z ∧ z < 55 ∧ x*(2+V) < 58 := by
  have h : 9/100*x < q := by nlinarith only [hc,hz,mul_nonneg hx.le hv]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hq,pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0),
      sq_nonneg x]
  · have h' : 5/26*z < q := by linarith only [hc,show 0 < x*(2+V) by positivity]
    have h'' := pow_lt_pow_left₀ h' (by positivity) (by decide : 2 ≠ 0)
    by_contra! hb
    nlinarith only [hq,h'',hb,sq_nonneg (z-55)]
  · linarith only [hc,hq,sq_nonneg (q-26/5)]

#print axioms bounds

end PlaneTilt

end
end Landau.Sharp
