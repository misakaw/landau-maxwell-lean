module

public import NewBounds.Dimension

@[expose] public section

namespace Landau.High.Better
open Landau.Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000


private theorem coordinate_ratio {q : ℝ} (hq : 4 ≤ q) :
    1 ≤ 2/largeP q ∧ 2/largeP q ≤ 1+(25/8)/Real.sqrt q := by
  have hp : 0 < q := by linarith
  have hr : 2 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) hp.le]
    linarith
  have hl := (higher hq).1
  refine ⟨(le_div_iff₀ hl).mpr (by rw [one_mul]; exact (higher hq).2.1),?_⟩
  rw [div_le_iff₀ hl,largeP]
  field_simp
  have hs := Real.sq_sqrt hp.le
  nlinarith only [hs,hr,hq,mul_nonneg (show 0 ≤ Real.sqrt q-2 by linarith)
    (show 0 ≤ q-4 by linarith)]

private theorem angular_ratio {q : ℝ} (hq : 4 ≤ q) :
    1 ≤ 2/((q+1)*largeTheta q*k q) ∧
    2/((q+1)*largeTheta q*k q) ≤ 1+5/q := by
  have hp : 0 < q := by linarith
  have hl := (higher hq).2.2.1
  have hk := k_pos (show 2 ≤ q by linarith)
  have hd : 0 < (q+1)*largeTheta q*k q := by positivity
  rw [le_div_iff₀ hd,div_le_iff₀ hd,largeTheta,k]
  constructor
  · field_simp
    nlinarith
  field_simp
  linarith only [hq,mul_nonneg (show 0 ≤ q-4 by linarith)
      (show 0 ≤ 10*q^2+13*q+28 by positivity)]

/-- In particular the high-dimensional denominator is (2+o(1))d. -/
theorem rate {d : ℕ} (hd : 5 ≤ d) :
    2 ≤ denominator d/(d:ℝ) ∧ denominator d/(d:ℝ) ≤
      2+(25/8)/Real.sqrt (qDim d)+5/qDim d := by
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 4 ≤ qDim d := by unfold qDim; linarith
  have h := coordinate_ratio hq
  have g := angular_ratio hq
  rw [show qDim d+1 = (d:ℝ) by rw [qDim]; ring] at g
  have hd₀ : 0 < (d:ℝ) := by linarith
  have hr : denominator d/(d:ℝ) =
      2/largeP (qDim d) + 2/((d:ℝ)*largeTheta (qDim d)*k (qDim d)) := by
    rw [denominator,ite_eq_right (show d ≠ 3 by omega),ite_eq_right (show d ≠ 4 by omega),constant]
    have hp := (higher hq).1
    have hθ := (higher hq).2.2.1
    have hk := k_pos (qDim_ge_two (by omega : 3 ≤ d))
    field_simp
  rw [hr]
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

theorem improvement {d : ℕ} (hd : 3 ≤ d) : denominator d < 128*(d:ℝ) := by
  by_cases h3 : d = 3
  · subst d
    norm_num [denominator]
  by_cases h4 : d = 4
  · subst d
    norm_num [denominator]
  have hd' : 5 ≤ d := by omega
  have hd'' : (5:ℝ) ≤ d := by exact_mod_cast hd'
  have hq : 4 ≤ qDim d := by unfold qDim; linarith
  have hr : 2 ≤ Real.sqrt (qDim d) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  apply (div_lt_iff₀ (show 0 < (d:ℝ) by linarith)).mp
  refine (rate hd').2.trans_lt ?_
  have hl := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25/8) (by norm_num) hr
  have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) (by norm_num) hq
  linarith only [hl,hh]


end
end Landau.High.Better
