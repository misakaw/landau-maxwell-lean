module
public import Sharp.Coins29Symmetry
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Ring.Finset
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

theorem centered (S : Finset α) (z : α → ℝ) :
    (𝔼 w, draw S z w) = 0 := symm S z (fun x => x) fun _ => rfl

theorem third (S : Finset α) (z : α → ℝ) :
    (𝔼 w, draw S z w ^ 3) = 0 := symm S z (fun x => x^3) fun x => by ring

theorem second (S : Finset α) (z : α → ℝ) :
    (𝔼 w, draw S z w ^ 2) = ∑ i ∈ S, z i ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [draw]
  | @insert i S hi ih =>
    have hu (w : Cube α) : draw (insert i S) z w = z i * bit w i + draw S z w :=
      Finset.sum_insert hi
    calc
      _ = (𝔼 w, (z i ^ 2 + draw S z w ^ 2)) := by
        apply reflect (toggle i)
        intro w
        rw [hu,hu,flip_coord,flip_rest hi]
        linear_combination 2 * z i ^ 2 * bit_sq w i
      _ = _ := by rw [Finset.expect_add_distrib,Fintype.expect_const,ih,Finset.sum_insert hi]

theorem fourth (S : Finset α) (z : α → ℝ) :
    (𝔼 w, draw S z w ^ 4) =
      3*(∑ i ∈ S, z i ^ 2)^2 - 2*∑ i ∈ S, z i ^ 4 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [draw]
  | @insert i S hi ih =>
    have hu (w : Cube α) : draw (insert i S) z w = z i * bit w i + draw S z w :=
      Finset.sum_insert hi
    calc
      _ = (𝔼 w, ((z i)^4 + (6*z i ^ 2)*draw S z w ^ 2 + draw S z w ^ 4)) := by
        apply reflect (toggle i)
        intro w
        rw [hu,hu,flip_coord,flip_rest hi]
        have hl : (z i * bit w i)^2 = z i ^ 2 := by rw [mul_pow,bit_sq,mul_one]
        rw [mul_neg]
        generalize z i * bit w i = a at hl ⊢
        linear_combination (2*(a^2+z i^2)+12*draw S z w^2)*hl
      _ = _ := by
        rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const,
          ← Finset.mul_expect,second,ih,Finset.sum_insert hi,Finset.sum_insert hi]
        ring

theorem cross (S : Finset α) (z y : α → ℝ) :
    (𝔼 w, draw S z w*draw S y w) = ∑ i ∈ S, z i*y i := by
  have hu (w : Cube α) :
      draw S (fun i => z i+y i) w ^ 2 =
        draw S z w ^ 2 + draw S y w ^ 2 + 2*(draw S z w*draw S y w) := by
    simp only [draw,add_mul,Finset.sum_add_distrib]
    ring
  have he (i : α) : (z i+y i)^2 = z i^2+y i^2+2*(z i*y i) := by ring
  have ht := second S (fun i => z i + y i)
  simp only [hu,he,Finset.expect_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_expect,← Finset.mul_sum,second] at ht
  linarith

#print axioms second
#print axioms fourth
#print axioms cross

end Coins
end
end Landau.Sharp
