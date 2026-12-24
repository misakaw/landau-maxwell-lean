module

public import Landau.SampleWalk

@[expose] public section

/-! A fourth moment bound for the increments. The reference point z
will be the state at the left endpoint. L is the length of the interval. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {C L T : ℝ}

theorem square_pair (x y : Space d) {b : ℝ} (hb : 0 ≤ b) :
    ((b + r2 (x+y))^2 + (b + r2 (x-y))^2)/2 ≤ (b+r2 x + 3*r2 y)^2 := by
  let a := ∑ i, x i * y i
  have hp : r2 (x+y) = r2 x + r2 y + 2*a := by
    unfold r2 a
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  have hn : r2 (x-y) = r2 x + r2 y - 2*a := by
    unfold r2 a
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  have ha : a^2 ≤ r2 x * r2 y := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hp,hn]
  nlinarith only [ha,mul_nonneg hb (r2_nonneg y),sq_nonneg (r2 y)]

theorem pair_combine {x y z w a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : (x^2+y^2)/2 ≤ a^2) (h₂ : (z^2+w^2)/2 ≤ b^2) (hL : 0 ≤ L) :
    ((x+L*z)^2 + (y+L*w)^2)/2 ≤ (a+L*b)^2 := by
  have hh : (x*z+y*w)^2 ≤ (2*a*b)^2 := by
    have hu := mul_le_mul (show x^2+y^2 ≤ 2*a^2 by linarith)
      (show z^2+w^2 ≤ 2*b^2 by linarith) (by positivity) (by positivity)
    nlinarith only [hu,sq_nonneg (x*w-y*z)]
  have hc : x*z+y*w ≤ 2*a*b := le_of_sq_le_sq hh (by positivity)
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg L),
    mul_le_mul_of_nonneg_left hc hL]

def incrementCost (L : ℝ) (z x : Space d) := r2 (x-z) + L * weight x

theorem incrementCost_nonneg (hL : 0 ≤ L) (z x : Space d) : 0 ≤ incrementCost L z x :=
  add_nonneg (r2_nonneg _) (mul_nonneg hL (weight_pos _).le)

theorem fourth_move (hL : 0 ≤ L) (x b σ z : Space d) (hδ : 0 ≤ δ) :
    (incrementCost L z (move δ x b σ true)^2 + incrementCost L z (move δ x b σ false)^2)/2 ≤
      (incrementCost L z (x + δ • b) + 3 * (1+L)*δ*r2 σ)^2 := by
  let u := x + δ • b
  let v := Real.sqrt δ • σ
  have hp := square_pair (u-z) v (b := 0) le_rfl
  have hq := square_pair u v (b := 1) zero_le_one
  simp only [zero_add] at hp
  have hi := pair_combine
    (add_nonneg (r2_nonneg _) (mul_nonneg (by norm_num) (r2_nonneg _)))
    (add_nonneg (add_nonneg zero_le_one (r2_nonneg _)) (mul_nonneg (by norm_num) (r2_nonneg _)))
    hp hq hL
  have he : r2 v = δ * r2 σ := by rw [show v = Real.sqrt δ • σ from rfl,r2_smul,Real.sq_sqrt hδ]
  have hv : (u-z)+v = u+v-z := by abel
  have hw : (u-z)-v = u-v-z := by abel
  rw [he,hv,hw] at hi
  change ((r2 (u+v-z)+L*(1+r2 (u+v)))^2+(r2 (u-v-z)+L*(1+r2 (u-v)))^2)/2 ≤
    (r2 (u-z)+L*(1+r2 u)+3*(1+L)*δ*r2 σ)^2
  exact hi.trans_eq (by ring)

theorem increment_drift (hL : 0 ≤ L) (x b z : Space d) (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    incrementCost L z (x+δ • b) ≤
      (1+δ)*incrementCost L z x + 2*(1+L)*δ*r2 b := by
  unfold incrementCost weight
  rw [show x+δ • b-z = (x-z)+δ • b by abel]
  nlinarith only [r2_pos_scale (x-z) b hδ hd,
    mul_le_mul_of_nonneg_left (r2_pos_scale x b hδ hd) hL,mul_nonneg hδ hL]

def incrementRate (C T : ℝ) := T + 5*(1+T)*C

theorem fourth_growth (hc : 0 ≤ C) (hp : 0 < L) (hL : L ≤ T)
    (x b σ z : Space d) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hb : r2 b ≤ C*weight x) (hs : r2 σ ≤ C*weight x) :
    (incrementCost L z (move δ x b σ true)^2 + incrementCost L z (move δ x b σ false)^2)/2 ≤
      (1+incrementRate C T * (δ/L))^2 * incrementCost L z x ^ 2 := by
  refine (fourth_move hp.le _ _ _ _ hδ).trans ?_
  rw [← mul_pow]
  have hx := incrementCost_nonneg hp.le z x
  apply pow_le_pow_left₀ (add_nonneg (incrementCost_nonneg hp.le _ _)
    (mul_nonneg (by positivity) (r2_nonneg _)))
  calc
    _ ≤ (1+δ)*incrementCost L z x + 5*(1+L)*δ*(C*weight x) := by
      nlinarith only [increment_drift hp.le x b z hδ hd,
        mul_le_mul_of_nonneg_left hb (show 0 ≤ (1+L)*δ by positivity),
        mul_le_mul_of_nonneg_left hs (show 0 ≤ (1+L)*δ by positivity)]
    _ ≤ (1+incrementRate C L*(δ/L))*incrementCost L z x := by
      have h₁ := mul_le_mul_of_nonneg_left
        (show L*weight x ≤ incrementCost L z x from le_add_of_nonneg_left (r2_nonneg _))
        (show 0 ≤ 5*(1+L)*C*(δ/L) by positivity)
      unfold incrementRate
      have he : δ/L * L = δ := div_mul_cancel₀ _ hp.ne'
      linear_combination h₁ - (incrementCost L z x + 5*(1+L)*C*weight x) * he
    _ ≤ _ := by
      have he : incrementRate C L ≤ incrementRate C T := by
        unfold incrementRate
        gcongr
      gcongr

end
end Landau.Velocity.Walk
