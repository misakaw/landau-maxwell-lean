module

public import Landau.WalkCost

@[expose] public section

/-!
# Symmetric finite-noise steps

The sign average is evaluated exactly before estimating the norm. This
cancellation is also used for differences in a synchronous coupling.
-/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {d : ℕ} {δ : ℝ}

def weight (x : Space d) := 1 + r2 x

@[fun_prop] theorem weight_cont : Continuous (weight (d := d)) :=
  continuous_const.add smooth_r2.continuous

theorem weight_ge (x : Space d) : 1 ≤ weight x := le_add_of_nonneg_right (r2_nonneg x)
theorem weight_pos (x : Space d) : 0 < weight x := zero_lt_one.trans_le (weight_ge x)

theorem coord_sq (x : Space d) (i : Fin d) : (x i)^2 ≤ r2 x :=
  Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem norm_sq (x : Space d) : ‖x‖^2 ≤ r2 x := by
  have ht : ‖x‖ ≤ Real.sqrt (r2 x) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    exact (Real.abs_le_sqrt (coord_sq x i))
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (Real.sq_sqrt (r2_nonneg _))

theorem r2_norm (x : Space d) : r2 x ≤ d*‖x‖^2 := by
  have hi (i : Fin d) : (x i)^2 ≤ ‖x‖^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq (by simp)

theorem norm_coeff {x y : Space d} {C : ℝ} (hc : 0 ≤ C) (h : r2 y ≤ C * weight x) :
    ‖y‖ ≤ Real.sqrt C * Real.sqrt (weight x) := by
  rw [← Real.sqrt_mul hc,Real.le_sqrt (norm_nonneg _)
    (mul_nonneg hc (weight_pos _).le)]
  exact (norm_sq y).trans h

theorem r2_pos_scale (x v : Space d) (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    r2 (x + δ • v) ≤ r2 x + δ*(r2 x + 2*r2 v) := by
  unfold r2
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  nlinarith only [mul_nonneg hδ (sq_nonneg (x i - v i)),
    mul_nonneg (mul_nonneg hδ (sub_nonneg.mpr hd)) (sq_nonneg (v i))]

theorem symmetric_cost (x v : Space d) :
    (r2 (x+v)+r2 (x-v))/2 = r2 x + r2 v := by
  unfold r2
  rw [← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring

def move (δ : ℝ) (x b σ : Space d) (a : Bool) :=
  if a then (x + δ • b) + Real.sqrt δ • σ else (x + δ • b) - Real.sqrt δ • σ

theorem move_diff (x b σ y v τ : Space d) (a : Bool) :
    move δ x b σ a - move δ y v τ a = move δ (x-y) (b-v) (σ-τ) a := by
  cases a <;> simp only [move,ite_true,ite_false,Bool.false_eq_true,smul_sub] <;> abel

theorem move_cost (x b σ : Space d) (hδ : 0 ≤ δ) :
    (r2 (move δ x b σ true)+r2 (move δ x b σ false))/2 =
    r2 (x+δ • b) + δ*r2 σ := by
  change (r2 ((x+δ • b)+Real.sqrt δ • σ)+r2 ((x+δ • b)-Real.sqrt δ • σ))/2 = _
  rw [symmetric_cost,r2_smul,Real.sq_sqrt hδ]

theorem move_growth (x b σ : Space d) (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    (r2 (move δ x b σ true)+r2 (move δ x b σ false))/2 ≤
      r2 x + δ*(r2 x + 2*r2 b + r2 σ) := by
  rw [move_cost _ _ _ hδ,mul_add δ (r2 x + _),← add_assoc]
  exact add_le_add (r2_pos_scale _ _ hδ hd) le_rfl

theorem move_weight (x b σ : Space d) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    {C : ℝ} (hb : r2 b ≤ C*weight x) (hs : r2 σ ≤ C*weight x) :
    (weight (move δ x b σ true)+weight (move δ x b σ false))/2 ≤
      (1+(1+3*C)*δ)*weight x := by
  have he := move_growth x b σ hδ hd
  have ht : r2 x + 2*r2 b + r2 σ ≤ (1+3*C)*weight x := by
    unfold weight at *
    linarith
  have hj := mul_le_mul_of_nonneg_left ht hδ
  unfold weight at *
  linarith only [he,hj]

end
end Landau.Velocity.Walk
