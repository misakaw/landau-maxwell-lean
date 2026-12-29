module
public import Sharp.SingleAxis29Average
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace SingleAxis
variable {d : ℕ}

open Landau.Velocity.Atom Landau.Velocity.Walk
open Recursion (Linear Index State LinMat swing bend basis)
open Matrix (vecMulVec)
open Flex (Mat)
open Hinge (Coefs diag carry pushed)
open scoped Matrix BigOperators
variable {q : ℕ}
variable {l r b c m n : ℝ} {Z : State (q+1)}
variable (k : Fin (q+1)) (u i j : Fin q) (a b : ℝ)

theorem hot_vec (x : Space (q+1)) :
    (swing k (axis k u) a b *ᵥ x) k = a*x (k.succAbove u) := by
  simp [swing,Matrix.mulVec,dotProduct,Matrix.vecMulVec_apply,axis,e,Fin.succAbove_ne]

theorem cold_vec (x : Space (q+1)) :
    (swing k (axis k u) a b *ᵥ x) (k.succAbove i) =
      -b*axis k u (k.succAbove i)*x k := by
  simp [swing,Matrix.mulVec,dotProduct,Matrix.vecMulVec_apply,e,
    Ne.symm (Fin.succAbove_ne k i)]

theorem hot_left (A : Mat (q+1)) (z : Fin (q+1)) :
    (swing k (axis k u) a b * A) k z = a*A (k.succAbove u) z :=
  hot_vec k u a b (fun y => A y z)

theorem cold_left (A : Mat (q+1)) (z : Fin (q+1)) :
    (swing k (axis k u) a b * A) (k.succAbove i) z =
      -b*axis k u (k.succAbove i)*A k z :=
  cold_vec k u i a b (fun y => A y z)

theorem hot_right (A : Mat (q+1)) (z : Fin (q+1)) :
    (A*(swing k (axis k u) a b)ᵀ) z k = a*A z (k.succAbove u) := by
  change ((A*(swing k (axis k u) a b)ᵀ)ᵀ) k z = _
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,hot_left]
  rfl

theorem cold_right (A : Mat (q+1)) (z : Fin (q+1)) :
    (A*(swing k (axis k u) a b)ᵀ) z (k.succAbove i) =
      -b*axis k u (k.succAbove i)*A z k := by
  change ((A*(swing k (axis k u) a b)ᵀ)ᵀ) (k.succAbove i) z = _
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,cold_left]
  rfl

theorem axis_pick (f : Fin q → ℝ) :
    (𝔼 u, axis k u (k.succAbove i)*f u) = (q:ℝ)⁻¹*f i := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin,at_cold]
  simp [div_eq_inv_mul]

theorem axis_square (i j : Fin (q+1)) :
    (𝔼 u, axis k u i * axis k u j) = diag k 0 (q:ℝ)⁻¹ i j := by
  rcases Fin.eq_self_or_eq_succAbove k i with rfl|⟨a,rfl⟩
  · simp [at_hot,diag,Hinge.split,Matrix.diagonal_apply]
  rcases Fin.eq_self_or_eq_succAbove k j with rfl|⟨b,rfl⟩
  · simp [at_hot,diag,Fin.succAbove_ne]
  rw [axis_pick k a (fun u => axis k u (k.succAbove b))]
  simp [at_cold,diag,Matrix.diagonal_apply,Hinge.split,eq_comm]

#print axioms cold_right
#print axioms axis_square

end SingleAxis
end
end Landau.Sharp
