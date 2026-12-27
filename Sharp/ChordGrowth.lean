module
public import Sharp.ChordStep
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

def gainRate (d : ℕ) := 4*(count d/order d)
def gain (d : ℕ) (h : ℝ) := 1 + gainRate d*h

theorem gainRate_nonneg (hd : 2 ≤ d) : 0 ≤ gainRate d := by
  have := count_nonneg d
  have := order_pos hd
  unfold gainRate
  positivity

theorem gain_ge (hd : 2 ≤ d) (hh : 0 ≤ h) : 1 ≤ gain d h :=
  le_add_of_nonneg_right (mul_nonneg (gainRate_nonneg hd) hh)

theorem drift_sq_le (hh : 0 ≤ h) (hle : h ≤ 1) : (1-2*h)^2 ≤ 1 := by
  nlinarith

theorem turn_lower (hd : 2 ≤ d) (hh : 0 ≤ h) (a : Event d) (x : Space d) :
    (1-2*h)^2*r2 x ≤ r2 (turn h a x) := by
  have := count_nonneg d
  have := order_pos hd
  rcases a with ⟨i|⟨i,j⟩,b⟩
  · simp only [turn,r2_smul,le_refl]
  rw [turn_spin_square hd hh]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (r2_nonneg _))

theorem turn_upper (hd : 2 ≤ d) (hh : 0 ≤ h) (hle : h ≤ 1)
    (a : Event d) (x : Space d) :
    r2 (turn h a x) ≤ gain d h * r2 x := by
  have := count_nonneg d
  have := order_pos hd
  have hx := mul_le_mul_of_nonneg_right (drift_sq_le hh hle) (r2_nonneg x)
  rcases a with ⟨i|⟨i,j⟩,b⟩
  · simp only [turn,r2_smul]
    exact hx.trans (mul_le_mul_of_nonneg_right (gain_ge hd hh) (r2_nonneg x))
  rw [turn_spin_square hd hh]
  have hs := mul_le_mul_of_nonneg_left (spinVec_bound x i j)
    (show 0 ≤ h*(count d/order d) by positivity)
  unfold gain gainRate
  linarith only [hx,hs]

theorem turn_diff (hd : 2 ≤ d) (hh : 0 ≤ h) (hle : h ≤ 1)
    (a : Event d) (x : Space d) :
    |r2 (turn h a x) - r2 x| ≤ (4+gainRate d)*h*r2 x := by
  have h₀ := mul_nonneg (sq_nonneg h) (r2_nonneg x)
  have h₁ := mul_nonneg (mul_nonneg (gainRate_nonneg hd) hh) (r2_nonneg x)
  have h₂ := mul_nonneg hh (r2_nonneg x)
  have hu := turn_upper hd hh hle a x
  unfold gain at hu
  exact abs_le.mpr ⟨by linarith only [turn_lower hd hh a x,h₀,h₁],
    by linarith only [h₂,hu]⟩

theorem shift_bound {M : Space d} (hM : ∀ i, M i ≤ 2)
    (hh : 0 ≤ h) (a : Event d) :
    r2 (shift M h a) ≤ (4*count d)*h := by
  have := count_nonneg d
  rcases a with ⟨i|⟨i,j⟩,b⟩
  · simp only [shift,r2_smul,basis_r2,mul_one,mul_pow,Real.sq_sqrt hh,
      Real.sq_sqrt (show 0 ≤ 2*count d by positivity)]
    rcases le_total 0 (M i) with hi|hi
    · rw [Real.sq_sqrt hi]
      linarith only [mul_le_mul_of_nonneg_left (hM i)
        (show 0 ≤ h*(2*count d) by positivity)]
    rw [Real.sqrt_eq_zero_of_nonpos hi]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity
  simp only [shift,r2,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero]
  positivity

#print axioms turn_upper
#print axioms shift_bound

end Chord

end
end Landau.Sharp
