module
public import Sharp.Splice29Seed
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quarry

open Splice (Draw Slot Diagram book ID read Leaf refresh)
open Sill (State)
open scoped BigOperators
variable {q : ℕ} [NeZero q]

theorem peel (n : ℕ) (i : Slot) (f : Draw q → ℝ) (g : Draw q → Fin q → ℝ)
    (h : ∀ v u, f (Function.update v i u) = g v u) :
    (q:ℝ)^(n+1)*(𝔼 v, f v) = (q:ℝ)^n*(𝔼 v, ∑ j, g v j) := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [refresh i f,pow_succ,mul_assoc,Finset.mul_expect]
  refine congrArg ((q:ℝ)^n * ·) (Finset.expect_congr rfl fun v _ => ?_)
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,mul_div_cancel₀ _ hq]
  exact Finset.sum_congr rfl fun u _ => h v u

theorem slots1 (f : Fin q → ℝ) :
    (q:ℝ)^1*(𝔼 v : Draw q, f (v 0)) = ∑ j, f j := by
  rw [pow_one]
  exact Splice.one_slot f

theorem slots2 (f : Fin q → Fin q → ℝ) :
    (q:ℝ)^2*(𝔼 v : Draw q, f (v 0) (v 1)) =
      ∑ i0, ∑ i1, f i0 i1 := by
  rw [peel 1 1 (fun v : Draw q => f (v 0) (v 1)) (fun (v : Draw q) u => f (v 0) u) (by
    intro v u
    simp [show (0:Slot) ≠ 1 by decide])]
  exact slots1 (fun i0 => ∑ i1, f i0 i1)

theorem slots3 (f : Fin q → Fin q → Fin q → ℝ) :
    (q:ℝ)^3*(𝔼 v : Draw q, f (v 0) (v 1) (v 2)) =
      ∑ i0, ∑ i1, ∑ i2, f i0 i1 i2 := by
  rw [peel 2 2 (fun v : Draw q => f (v 0) (v 1) (v 2)) (fun (v : Draw q) u => f (v 0) (v 1) u) (by
    intro v u
    simp [show (0:Slot) ≠ 2 by decide, show (1:Slot) ≠ 2 by decide])]
  exact slots2 (fun i0 i1 => ∑ i2, f i0 i1 i2)

theorem slots4 (f : Fin q → Fin q → Fin q → Fin q → ℝ) :
    (q:ℝ)^4*(𝔼 v : Draw q, f (v 0) (v 1) (v 2) (v 3)) =
      ∑ i0, ∑ i1, ∑ i2, ∑ i3, f i0 i1 i2 i3 := by
  rw [peel 3 3 (fun v : Draw q => f (v 0) (v 1) (v 2) (v 3)) (fun (v : Draw q) u => f (v 0) (v 1) (v 2) u) (by
    intro v u
    simp [show (0:Slot) ≠ 3 by decide, show (1:Slot) ≠ 3 by decide, show (2:Slot) ≠ 3 by decide])]
  exact slots3 (fun i0 i1 i2 => ∑ i3, f i0 i1 i2 i3)

#print axioms slots4

end Quarry
end
end Landau.Sharp
