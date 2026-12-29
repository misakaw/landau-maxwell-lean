module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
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
variable {α : Type*}

abbrev Cube (α : Type*) := α → Bool

def bit (w : Cube α) (i : α) : ℝ := if w i then 1 else -1

theorem bit_sq (w : Cube α) (i : α) : bit w i ^ 2 = 1 := by
  unfold bit
  split <;> norm_num

def draw (S : Finset α) (z : α → ℝ) (w : Cube α) := ∑ i ∈ S, z i * bit w i

def invol {X : Type*} (f : X → X) (h : ∀ x, f (f x) = x) : Equiv.Perm X := ⟨f,f,h,h⟩

def toggle [DecidableEq α] (i : α) : Equiv.Perm (Cube α) :=
  invol (fun w => Function.update w i (!(w i))) (by
    intro w
    funext j
    by_cases h : j=i <;> simp [h])

theorem flip_coord [DecidableEq α] (w : Cube α) (i : α) :
    bit (toggle i w) i = -bit w i := by
  cases h : w i <;> simp [bit,toggle,invol,h]

theorem flip_rest [DecidableEq α] {i : α} {S : Finset α} (hi : i ∉ S)
    (z : α → ℝ) (w : Cube α) :
    draw S z (toggle i w) = draw S z w := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ≠ i := by rintro rfl; exact hi hj
  simp [bit,toggle,invol,h]

variable [Fintype α] [DecidableEq α]

theorem reflect (e : Equiv.Perm (Cube α)) (f g : Cube α → ℝ)
    (h : ∀ w, f w + f (e w) = 2*g w) :
    (𝔼 w, f w) = 𝔼 w, g w := by
  have he : (𝔼 w, f w) = 𝔼 w, f (e w) :=
    (Fintype.expect_equiv e (fun w => f (e w)) f fun _ => rfl).symm
  have hh : (𝔼 w, (f w + f (e w))) = 𝔼 w, 2*g w :=
    congrArg (fun F : Cube α → ℝ => 𝔼 w, F w) (funext h)
  rw [Finset.expect_add_distrib,← Finset.mul_expect] at hh
  linarith

theorem symm (S : Finset α) (z : α → ℝ) (f : ℝ → ℝ) (h : ∀ x, f (-x) = -f x) :
    (𝔼 w, f (draw S z w)) = 0 := by
  let e : Equiv.Perm (Cube α) :=
    invol (fun w i => !(w i)) (by intro w; funext i; simp)
  have he (w : Cube α) : draw S z (e w) = -draw S z w := by
    rw [draw,draw,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hw : w i <;> simp [bit,e,invol,hw]
  rw [← Fintype.expect_const (ι := Cube α) (0:ℝ)]
  exact reflect e _ _ fun w => by rw [he,h]; ring

#print axioms symm

end Coins
end
end Landau.Sharp
