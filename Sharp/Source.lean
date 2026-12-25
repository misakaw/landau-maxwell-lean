module
public import Sharp.Early

@[expose] public section
namespace Landau.Sharp
open Set
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem transverse_source {δ β m L : ℝ} (hd : δ ≤ 1/4)
    (hb : 0 ≤ β) (hb' : β ≤ 1/3) (hm : 0 < m) (hm' : m ≤ 2*(1+β))
    (hL : 5*β/2 ≤ 3*δ → L ≤ 11/5) :
    (3*δ-5/2)/m + max (3*δ-5*β/2) 0 * (L-1/m) ≤ 2/5 := by
  rcases le_total (3*δ) (5*β/2) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul, add_zero]
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le) (by norm_num)
  rw [max_eq_left (sub_nonneg.mpr h)]
  have hpen : 5*(1-2*β)/4 ≤ 5*(1-β)/(2*m) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hm' (by linarith : 0 ≤ 1-2*β),sq_nonneg β]
  have hmain := mul_le_mul_of_nonneg_left (hL h) (sub_nonneg.mpr h)
  have hsplit : (3*δ-5/2)/m + (3*δ-5*β/2)*(L-1/m) =
      (3*δ-5*β/2)*L - 5*(1-β)/(2*m) := by ring
  rw [hsplit]
  linarith only [hb, hd, hpen, hmain]

theorem refined_source {δ β z j a L P : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hb : 0 ≤ β) (hb' : β ≤ 1/3) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hj : 0 ≤ j) (hj' : j ≤ 1)
    (ha : δ * (1 + (1-δ)*j*z) ≤ a)
    (hL : L ≤ 1/a) (hP : P ≤ 2/5) :
    z*δ*j*((3*(1-δ)+β/2)*L + P) ≤ 19/6 * z / (1+z) := by
  have hr : 0 ≤ 1-δ := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h₁ : δ*j*L ≤ 1/(1+(1-δ)*z) := by
    apply (mul_le_mul_of_nonneg_left hL (show 0 ≤ δ*j by positivity)).trans
    field_simp
    nlinarith only [ha, mul_le_mul_of_nonneg_left hj' hd.le]
  have h₂ : δ*j*P ≤ 2/5 * δ := by
    nlinarith only [mul_le_mul_of_nonneg_left hP (show 0 ≤ δ*j by positivity),
      mul_le_mul_of_nonneg_left hj' hd.le]
  have h₃ : (3*(1-δ)+β/2)/(1+(1-δ)*z)+2/5*δ ≤ (3+β/2)/(1+z) := by
    have hfac : (1+z)*(1+(1-δ)*z) ≤ 4 := by
      have ha' : 1+(1-δ)*z ≤ 2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1+z by positivity), hz']
    have hβ : β*z ≤ 1/3 := by nlinarith
    have h₄ : 2/5*((1+z)*(1+(1-δ)*z)) ≤ 3-β*z/2 := by linarith
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h₄ hd.le]
  have h₅ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3*(1-δ)+β/2 by positivity)
  have h₆ : δ*j*((3*(1-δ)+β/2)*L + P) ≤ (3+β/2)/(1+z) := by
    apply le_trans _ h₃
    rw [show (3*(1-δ)+β/2)/(1+(1-δ)*z) = (3*(1-δ)+β/2)*(1/(1+(1-δ)*z)) by ring]
    linarith only [h₅,h₂]
  calc
    _ = z * (δ*j*((3*(1-δ)+β/2)*L + P)) := by ring
    _ ≤ z * ((3+β/2)/(1+z)) := mul_le_mul_of_nonneg_left h₆ hz
    _ ≤ _ := by field_simp; nlinarith

#print axioms transverse_source
#print axioms refined_source
end Landau.Sharp
