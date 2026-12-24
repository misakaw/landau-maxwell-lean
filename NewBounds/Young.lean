module

public import NewBounds.MovingPlane

@[expose] public section

namespace Landau.High.Better
open Landau.Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000


/-- One scalar condition covers the temperature gap and both row bounds.
p multiplies the sum of squared coordinate defects. θ is the retained
fraction of the spherical gain. -/
def Certificate (q b p θ : ℝ) : Prop :=
  0 < p ∧ p ≤ 2 ∧ 0 < θ ∧ θ < 1 ∧ b ≤ 3/2 ∧
  ∀ X W : ℝ, X^2+(q+1)^2/q ≤ W^2 →
    (6-4*b)*((q+1)/q)*X + (1+b)^2/(4*q)*(q+1)*max 4 (Real.sqrt 2*W) +
    remainder q b θ + 1/128 ≤ (2-p)*W^2

theorem low_or_high {a A B L E w : ℝ} (ha : 0 < w) (hh : w < a)
    (hL : A^2/(4*a)+4*B+E ≤ a*L)
    (hH : A^2/(4*(a-w))+B^2/(2*w)+E ≤ (a-w)*L)
    {X W : ℝ} (hw : X^2+L ≤ W^2) :
    A*X+B*max 4 (Real.sqrt 2*W)+E ≤ a*W^2 := by
  have h₁ (t : ℝ) (ht : 0 < t) : A*X ≤ t*X^2+A^2/(4*t) := by
    field_simp
    linarith only [sq_nonneg (2*t*X-A)]
  rcases le_total (Real.sqrt 2*W) 4 with hl|hl
  · rw [max_eq_left hl]
    have hap := ha.trans hh
    linarith only [h₁ a hap, hL, mul_le_mul_of_nonneg_left hw hap.le]
  rw [max_eq_right hl]
  have h₂ : B*(Real.sqrt 2*W) ≤ w*W^2+B^2/(2*w) := by
    field_simp
    have hsq := sq_nonneg (2*w*W-B*Real.sqrt 2)
    rw [sub_sq,mul_pow B,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hsq
    linarith only [hsq]
  have hap := sub_pos.mpr hh
  linarith only [h₁ _ hap,h₂,hH,mul_le_mul_of_nonneg_left hw hap.le]

theorem three : Certificate 2 (3/4) (2/9) (5/8) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  intro X W hw
  rw [add_assoc _ (remainder ..)]
  apply low_or_high (w := 3/10) _ _ _ _ hw <;> norm_num [remainder,k]

theorem four : Certificate 3 (3/4) (3/5) (6/7) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  intro X W hw
  rw [add_assoc _ (remainder ..)]
  apply low_or_high (w := 1/4) _ _ _ _ hw <;> norm_num [remainder,k]


end
end Landau.High.Better
