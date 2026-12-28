module
public import Sharp.ClockEnergy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Speed

/-- The linear temperature coefficient in the axis velocity. -/
def skew (q g L t x : ℝ) :=
  Real.exp (-(2*g*(1-x)+L*x)*t) *
    (1/(2*t)-((2*g+1/q)*(1-x)+L*x)+2*t*g*(1-x)*(g*(1-x)+L*x))

theorem exp_sq {y : ℝ} (hy : 0 ≤ y) : (1-y)^2 ≤ Real.exp y := by
  have he : Real.exp (y/2) = Real.exp (y/4)^2 := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have h : y ≤ Real.exp (y/2) := by
    rw [he]
    nlinarith only [sq_nonneg (1-y/4),pow_le_pow_left₀
      (by linarith : (0:ℝ) ≤ y/4+1) (Real.add_one_le_exp (y/4)) 2]
  have h' : 1-y ≤ Real.exp (y/2) := by linarith only [hy,Real.add_one_le_exp (y/2)]
  refine (sq_le_sq' (by linarith only [h]) h').trans_eq ?_
  rw [sq,← Real.exp_add]
  congr 1
  ring

theorem skew_upper {q g L x : ℝ} (hq : 0 < q) (hg : 0 ≤ g) (hL : 0 ≤ L)
    (ht : 0 < t) (hx : x ∈ Icc (0:ℝ) 1) : skew q g L t x ≤ 1/(2*t) := by
  have hx₁ := sub_nonneg.mpr hx.2
  have hx₀ := hx.1
  let y := (2*g*(1-x)+L*x)*t
  have hy : 0 ≤ y := by unfold y; positivity
  rw [skew,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← mul_div_assoc,
    le_div_iff₀ (by positivity : 0 < 2*t)]
  rw [mul_one]
  apply le_trans _ (exp_sq hy)
  have h₁ := mul_nonneg (by positivity : 0 ≤ 2*t/q) hx₁
  have h₂ := sq_nonneg (L*x*t)
  unfold y
  field_simp
  field_simp at h₁
  nlinarith only [h₁,mul_nonneg hq.le h₂]

theorem skew_lower {q g L x : ℝ} (hq : 0 < q) (hg : 0 ≤ g) (hL : 0 ≤ L)
    (ht : 0 < t) (hx : x ∈ Icc (0:ℝ) 1) :
    1/(2*t) - ((3*g+1/q)*(1-x)+3*L*x/2) ≤ skew q g L t x := by
  have hx₁ := sub_nonneg.mpr hx.2
  have hx₀ := hx.1
  let y := (2*g*(1-x)+L*x)*t
  have hy : 0 ≤ y := by unfold y; positivity
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y))
    (by positivity : 0 ≤ 1/(2*t))
  have h₁ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))
    (by positivity : 0 ≤ (2*g+1/q)*(1-x)+L*x)
  have h₂ : 0 ≤ Real.exp (-y)*(2*t*g*(1-x)*(g*(1-x)+L*x)) := by positivity
  rw [skew,neg_mul]
  have he : (-y+1)*(1/(2*t)) = 1/(2*t)-g*(1-x)-L*x/2 := by
    unfold y
    field_simp
    ring
  rw [he] at hh
  unfold y at *
  linarith only [hh,h₁,h₂]

#print axioms skew_upper
#print axioms skew_lower

end Speed

end
end Landau.Sharp
