module
public import Sharp.Coins29Moments
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace Landau.Sharp
open Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Coins
variable {d : ℕ}

open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q T b : ℝ}
    {h : ι → ℝ} {z : ι → α → ℝ}

/-- Condition on the cold rotations and use one independent
Rademacher variable per time step and transverse coordinate. -/
def coefficient (h : ι → ℝ) (q : ℝ) (z : ι → α → ℝ) (p : ι × α) :=
  Real.sqrt (2*h p.1/q) * z p.1 p.2

def motion (h : ι → ℝ) (q : ℝ) (z : ι → α → ℝ) (w : Cube (ι × α)) :=
  draw Finset.univ (coefficient h q z) w

omit [DecidableEq α] [DecidableEq ι] in
theorem power (hq : 0 < q) (hh : ∀ i, 0 ≤ h i) (ht : ∑ i, h i = T)
    (hz : ∀ i, (∑ a, z i a ^ 2)/q = b) :
    ∑ p, coefficient h q z p ^ 2 = 2*T*b := by
  rw [Fintype.sum_prod_type,← ht,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hhi := hh i
  simp only [coefficient,mul_pow,Real.sq_sqrt (show 0 ≤ 2*h i/q by positivity),
    ← Finset.mul_sum]
  rw [← hz i]
  ring

theorem moments (hq : 0 < q) (hh : ∀ i, 0 ≤ h i) (ht : ∑ i, h i = T)
    (hz : ∀ i, (∑ a, z i a ^ 2)/q = b) :
    (𝔼 w, motion h q z w) = 0 ∧
    (𝔼 w, motion h q z w ^ 2) = 2*T*b ∧
    (𝔼 w, motion h q z w ^ 3) = 0 ∧
    (𝔼 w, motion h q z w ^ 4) ≤ 3*(2*T*b)^2 := by
  refine ⟨centered _ _,(second _ _).trans (power hq hh ht hz),third _ _,?_⟩
  unfold motion
  rw [fourth,power hq hh ht hz]
  exact sub_le_self _ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity))

theorem scaled (hq : 0 < q) (hh : ∀ i, 0 ≤ h i) (ht : ∑ i, h i = T)
    (hz : ∀ i, (∑ a, z i a ^ 2)/q = b) (y : ℝ) :
    (𝔼 w, (motion h q z w/y)^2) = 2*T*b/y^2 ∧
    (𝔼 w, (motion h q z w/y)^4) ≤ 3*(2*T*b/y^2)^2 := by
  obtain ⟨_,h₂,_,h₄⟩ := moments hq hh ht hz
  simp only [div_pow,← Finset.expect_div,h₂]
  refine ⟨trivial,(div_le_div_of_nonneg_right h₄ (by positivity)).trans_eq ?_⟩
  ring

#print axioms moments
#print axioms scaled

end Coins
end
end Landau.Sharp
