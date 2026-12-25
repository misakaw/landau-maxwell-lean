module

public import Sharp.Propagation
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def lateSlope (β : ℝ) := (1/(1+2*β) - 128/325)/(1+3*β/16)
def lateBracket (β u : ℝ) :=
  (3+β/2)*(1-u*lateSlope β)-5*(1-u)/(2*(1+u+2*β*u))

private theorem slope_upper {β : ℝ} (hb : 0 ≤ β) : lateSlope β ≤ 2/3 := by
  unfold lateSlope
  have h : 1/(1+2*β) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem late_mono {β x y : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3/16) :
    lateBracket β x ≤ lateBracket β y := by
  have hy0 := hx.trans hxy
  have hL : (3+β/2)*lateSlope β ≤ 19/9 := by
    linarith only [hb',mul_le_mul_of_nonneg_left (slope_upper hb)
      (by positivity : 0 ≤ 3+β/2)]
  have hD (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 3/16) : 1+u+2*β*u ≤ 21/16 := by
    nlinarith only [mul_le_mul_of_nonneg_right hb' hu, hu']
  have hm : (1+x+2*β*x)*(1+y+2*β*y) ≤ (21/16)*(21/16) :=
    mul_le_mul (hD x hx (hxy.trans hy)) (hD y hy0 hy) (by positivity) (by norm_num)
  have hgain : 19/9 * (y-x) ≤
      5*(1-x)/(2*(1+x+2*β*x)) - 5*(1-y)/(2*(1+y+2*β*y)) := by
    field_simp
    have hconst : 19/9*((1+x+2*β*x)*(1+y+2*β*y)) ≤ 5*(1+β) := by
      linarith only [hm,hb]
    nlinarith only [mul_le_mul_of_nonneg_right hconst (sub_nonneg.mpr hxy)]
  unfold lateBracket
  linarith only [hgain, mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hxy)]

def latePolynomial (β : ℝ) :=
  10174+209376*β+1094111*β^2+1383632*β^3+217615*β^4-63108*β^5-11700*β^6

theorem late_positive {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3) :
    0 < latePolynomial β := by
  have h : 0 ≤ 217615 - 63108*β - 11700*β^2 := by nlinarith
  have h0 : 0 < 10174+209376*β+1094111*β^2+1383632*β^3 := by positivity
  unfold latePolynomial
  linarith only [h0,mul_nonneg h (by positivity : 0 ≤ β^4)]

theorem late_endpoint {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3) :
    (1+β)/(1+3*β) * lateBracket β (3/16) < 1+β/(1+β) := by
  have he :
      (1+β/(1+β) - (1+β)/(1+3*β)*lateBracket β (3/16)) *
      (650*(1+β)*(1+3*β)*(1+2*β)*(16+3*β)*(19+6*β)) = latePolynomial β := by
    unfold lateBracket lateSlope latePolynomial
    field_simp
    ring
  have hp := late_positive hb hb'
  rw [← he] at hp
  exact sub_pos.mp (pos_of_mul_pos_left hp (by positivity))

theorem late_source {β u j : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3)
    (hu : 0 ≤ u) (hu' : u ≤ 3/16) (hj' : j ≤ 1/(1+3*β)) :
    (1+β)*j*lateBracket β u < 1+β/(1+β) := by
  have h0 : 0 ≤ lateBracket β 0 := by
    unfold lateBracket
    simp only [zero_mul, mul_zero, add_zero, sub_zero, mul_one]
    linarith
  have hb0 := h0.trans (late_mono hb hb' (le_refl 0) hu hu')
  apply lt_of_le_of_lt _ (late_endpoint hb hb')
  apply mul_le_mul _ (late_mono hb hb' hu hu' le_rfl) hb0 (by positivity)
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left hj' (by positivity)

theorem late_time {t : ℝ} (hu : Real.exp (-2*t) ≤ 3/16) : 3/4 < t := by
  have h : Real.exp (4*t) ≥ (16/3)^2 := by
    have h0 : 16/3 ≤ Real.exp (2*t) := by
      rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)] at hu
      linarith
    rw [show 4*t = (2:ℕ)*(2*t) by norm_num; ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) h0 2
  have h1 : Real.exp 3 < (16/3)^2 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_natCast_mul]
    norm_num
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3]
  have h2 := Real.exp_lt_exp.mp (h1.trans_le h)
  linarith

theorem late_physical {β t : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/3)
    (hu : Real.exp (-2*t) ≤ 3/16) :
    (1+β)*Real.exp (-4*β*t)*lateBracket β (Real.exp (-2*t)) < 1+β/(1+β) := by
  apply late_source hb hb' (Real.exp_pos _).le hu
  rw [show -4*β*t = -(4*β*t) by ring, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (by
    linarith only [Real.add_one_le_exp (4*β*t),mul_le_mul_of_nonneg_left (late_time hu).le hb])

#print axioms late_source
#print axioms late_physical
end
end Landau.Sharp
