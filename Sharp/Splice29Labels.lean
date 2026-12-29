module
public import Sharp.Sill29Modes
public import Mathlib.Algebra.BigOperators.Expect
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Splice

open Sill (State Data Coord view step drive drift gap slope diag edge gust wind)
open LatticeFlow (Bounded Coeff Motion Expansion Generates)
open scoped BigOperators
variable {q : ℕ}
/-- Four ordinary summation indices suffice for the initial word.
The last three slots can independently sample the noise and the two
trace variables in the coefficient of a product. -/
abbrev Slot := Fin 7
abbrev Draw (q : ℕ) := Slot → Fin q

def swapAt (i : Slot) : Draw q × Fin q ≃ Draw q × Fin q where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv := by rintro ⟨v,t⟩; simp
  right_inv := by rintro ⟨v,t⟩; simp

theorem twice {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]

variable [NeZero q]

theorem refresh (i : Slot) (f : Draw q → ℝ) :
    (𝔼 v, f v) = 𝔼 v, 𝔼 u, f (Function.update v i u) := by
  have h := Fintype.expect_equiv (swapAt (q:=q) i)
    (fun p => f p.1) (fun p => f (Function.update p.1 i p.2)) (by
      rintro ⟨v,u⟩
      simp [swapAt])
  rw [twice,twice] at h
  simpa only [Fintype.expect_const] using h

theorem identify (i j : Slot) (h : i ≠ j) (f : Draw q → ℝ) :
    (𝔼 v, diag (v i) (v j) * f v) =
      (q:ℝ)⁻¹*(𝔼 v, f (Function.update v i (v j))) := by
  rw [refresh i (fun v => diag (v i) (v j) * f v),Finset.mul_expect]
  refine Finset.expect_congr rfl fun v _ => ?_
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_eq_inv_mul]
  simp [Function.update_of_ne h.symm,diag]

#print axioms identify

end Splice
end
end Landau.Sharp
