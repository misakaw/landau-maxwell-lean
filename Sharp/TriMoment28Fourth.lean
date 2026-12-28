module
public import Sharp.TriMoment28Stein
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Angular

variable {N : ℕ}

theorem spin_fourth_step (a : ℕ → ℝ) (i : ℕ) :
    Arc.uniform (fun σ => spin a (i+1) σ ^ 4) =
      Arc.uniform (fun σ => spin a i σ ^ 4) + 6*(a i)^2 * budget a i + (a i)^4 := by
  rw [Arc.uniform_succ,← mean_square a i,
    ← uniform_const ((a i)^4) i,← uniform_scale,← uniform_add,← uniform_add,
    ← uniform_add,div_eq_inv_mul,← uniform_scale]
  apply congrArg Arc.uniform
  funext σ
  simp only [spin,Fin.cons_zero,Fin.cons_succ,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem spin_fourth (a : ℕ → ℝ) (i : ℕ) :
    Arc.uniform (fun σ => spin a i σ ^ 4) ≤ 3*budget a i^2 := by
  induction i with
  | zero => simp [spin,budget,Arc.uniform]
  | succ i ih =>
    rw [spin_fourth_step,budget_step]
    linarith only [ih,sq_nonneg ((a i)^2)]

theorem variance_bound (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) :
    budget (jumps q N) N ≤ -2*Real.log q := by
  simpa only [Arc.clock_end q hn] using budget_bound hq hn N

theorem angle_fourth (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) :
    Arc.uniform (fun σ => angle q N σ ^ 4) ≤ 3*(-2*Real.log q)^2 :=
  (spin_fourth (jumps q N) N).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (budget_nonneg _ _) (variance_bound hq hn) 2) (by norm_num))

theorem time_width (hq : q ∈ Icc (1/2:ℝ) 1) :
    (q^3)^2 * (-2*Real.log q) ≤ (1-q^4)/2 := by
  have hp : 0 < q := by linarith only [hq.1]
  have ht := Real.log_le_sub_one_of_pos (show 0 < (q^4)⁻¹ by positivity)
  rw [Real.log_inv,Real.log_pow] at ht
  norm_num at ht
  have hx : q^4 * (-2*Real.log q) ≤ (1-q^4)/2 := by
    have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ q^4 by positivity)
    rw [mul_add,mul_inv_cancel₀ (by positivity)] at he
    linarith only [he]
  have hz : 0 ≤ -2*Real.log q := by linarith only [Real.log_nonpos hp.le hq.2]
  rw [show (q^3)^2 = q^2 * q^4 by ring,mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (by positivity) hz)
    (pow_le_one₀ hp.le hq.2)).trans hx

theorem angle_price (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) :
    (q^3)^4 * Arc.uniform (fun σ => angle q N σ ^ 4) ≤ 3/4 * (1-q^4)^2 := by
  have hz : 0 ≤ -2*Real.log q :=
    (budget_nonneg _ _).trans (variance_bound hq hn)
  have ht := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hz) (time_width hq) 2
  linarith only [ht, mul_le_mul_of_nonneg_left (angle_fourth hq hn)
    (show 0 ≤ (q^3)^4 by positivity)]

end Angular

#print axioms Angular.angle_price

end
end Landau.Sharp.TriMoment
