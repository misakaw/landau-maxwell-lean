module
public import Sharp.TriMoment28Tree
public import Sharp.Arc28Tree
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

open Arc (clock lost clock_start clock_end clock_range lost_range)
variable {N : ℕ}

def spin (a : ℕ → ℝ) : (i : ℕ) → BoolPattern i → ℝ
  | 0, _ => 0
  | i+1, σ => spin a i (fun j => σ j.succ) + (if σ 0 then a i else -a i)

def budget (a : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, (a j)^2

theorem budget_step (a : ℕ → ℝ) (i : ℕ) :
    budget a (i+1) = budget a i + (a i)^2 := Finset.sum_range_succ _ _

theorem budget_nonneg (a : ℕ → ℝ) (i : ℕ) : 0 ≤ budget a i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mean_zero (a : ℕ → ℝ) (i : ℕ) : Arc.uniform (spin a i) = 0 := by
  induction i with
  | zero => simp [Arc.uniform,spin]
  | succ i ih =>
    rw [Arc.uniform_succ]
    simp only [spin,Fin.cons_zero,Fin.cons_succ,ite_true,Bool.false_eq_true,ite_false,
      Arc.uniform,Finset.sum_add_distrib,Finset.sum_neg_distrib] at *
    linarith only [ih]

theorem uniform_const (c : ℝ) (i : ℕ) : Arc.uniform (fun _ : BoolPattern i => c) = c := by
  simp [Arc.uniform]

theorem mean_square (a : ℕ → ℝ) (i : ℕ) :
    Arc.uniform (fun σ => spin a i σ ^ 2) = budget a i := by
  induction i with
  | zero => simp [Arc.uniform,spin,budget]
  | succ i ih =>
    rw [Arc.uniform_succ,budget_step]
    have he := uniform_const (a i ^ 2) i
    simp only [spin,Fin.cons_zero,Fin.cons_succ,ite_true,Bool.false_eq_true,ite_false,
      Arc.uniform,add_sq,neg_sq,mul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib] at *
    linarith only [he,ih]

/-- Square-root time increments. Their total variance is at most the physical time. -/
def jumps (q : ℝ) (N i : ℕ) := Real.sqrt (2*lost q N i)

def angle (q : ℝ) (N : ℕ) := spin (jumps q N) N

theorem jump_bound (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (i : ℕ) :
    |jumps q N i| ≤ Real.sqrt (2/N) := by
  rw [jumps,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (lost_range hq hn i).2 (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring)))

theorem budget_bound (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (i : ℕ) :
    budget (jumps q N) i ≤ -2*Real.log (clock q N i) := by
  induction i with
  | zero => simp [budget,clock_start hq hn]
  | succ i ih =>
    have h₁ := (clock_range hq hn i).1
    have h₂ := (clock_range hq hn (i+1)).1
    rw [Arc.clock_step hq hn] at h₂
    have h₃ := pos_of_mul_pos_right h₂ h₁.le
    have h₄ := (lost_range hq hn i).1
    rw [budget_step,jumps,Real.sq_sqrt (by positivity),Arc.clock_step hq hn,
        Real.log_mul h₁.ne' h₃.ne']
    linarith only [ih,Real.log_le_sub_one_of_pos h₃]

theorem angle_variance (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) :
    Arc.uniform (fun σ => angle q N σ ^ 2) ≤ -2*Real.log q := by
  have ht := budget_bound hq hn N
  rw [clock_end q hn] at ht
  rwa [angle,mean_square]

end Angular

#print axioms Angular.mean_zero
#print axioms Angular.angle_variance

end
end Landau.Sharp.TriMoment
