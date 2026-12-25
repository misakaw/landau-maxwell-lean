module
public import Sharp.Fisher

@[expose] public section
namespace Landau.Sharp
open Set
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem time_comparison {t B c : ℝ} (hs : scale t ≤ c)
    (he : 1 < (1-c) * Real.exp (2*B)) : t < B := by
  by_contra! h
  have hsc : 1-c ≤ Real.exp (-2*t) := by unfold scale at hs; linarith
  apply he.not_ge
  calc
    _ ≤ Real.exp (-2*t) * Real.exp (2*B) :=
        mul_le_mul_of_nonneg_right hsc (Real.exp_pos _).le
    _ ≤ 1 := by rw [← Real.exp_add, Real.exp_le_one_iff]; linarith

/-- All times entering the eleven moment checks lie in the intervals certified. -/
theorem moment_times {t : ℝ} :
    (scale t ≤ 13/16 → t < 17/20) ∧ (scale t ≤ 1/20 → t < 27/1000) := by
  constructor
  · intro hs
    apply time_comparison hs
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17/1000 + 1)
      (Real.add_one_le_exp (17/1000)) 100
    rw [← Real.exp_natCast_mul] at h
    rw [show 2*(17/20:ℝ) = (100:ℕ)*(17/1000:ℝ) by norm_num]
    linarith only [h]
  intro hs
  apply time_comparison hs
  linarith only [Real.add_one_le_exp (2*(27/1000))]

/-- The two charts in TraceAll cover the whole remaining rectangle.
No time or dimension grid is used in this reduction. -/
theorem chart_cover {s l β : ℝ} (hs : 0 < s) (hs' : s ≤ 13/16)
    (hb : β ≤ 1/6) (hl : 0 ≤ l) (hl' : l ≤ 1+β) :
    ∃ b c : ℝ, 0 < b ∧ c ∈ Icc (0:ℝ) 1 ∧
      ((b ≤ 13/16 ∧ s = b ∧ l = b*c) ∨
       (b ≤ 117/100 ∧ s = b*c ∧ l = b)) := by
  by_cases h : l ≤ s
  · exact ⟨s,l/s,hs,⟨div_nonneg hl hs.le,(div_le_one hs).mpr h⟩,
      Or.inl ⟨hs',rfl,(mul_div_cancel₀ _ hs.ne').symm⟩⟩
  have hl0 := hs.trans (lt_of_not_ge h)
  exact ⟨l,s/l,hl0,⟨div_nonneg hs.le hl0.le,(div_le_one hl0).mpr (le_of_not_ge h)⟩,
    Or.inr ⟨by linarith,(mul_div_cancel₀ _ hl0.ne').symm,rfl⟩⟩

/-- The dimension parameter and the scaled temperature in the remaining region. -/
theorem parameters {d : ℕ} (hd : 7 ≤ d) {δ s : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hl : δ / (1 + 1/((d:ℝ)-1)) ≤ s) :
    0 < 1/((d:ℝ)-1) ∧ 1/((d:ℝ)-1) ≤ 1/6 ∧
    0 < δ/s ∧ δ/s ≤ 1+1/((d:ℝ)-1) := by
  have hd' : 7 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  have ha : 0 < 1+1/((d:ℝ)-1) := by positivity
  refine ⟨by positivity,?_,div_pos hδ hs,?_⟩
  · rw [div_le_div_iff₀ hp (by norm_num)]
    linarith
  rw [div_le_iff₀ hs, mul_comm]
  exact (div_le_iff₀ ha).mp hl

#print axioms moment_times
#print axioms chart_cover
#print axioms parameters
end Landau.Sharp
