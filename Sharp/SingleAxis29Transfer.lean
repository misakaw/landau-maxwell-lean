module
public import Sharp.SingleAxis29Vanish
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
variable (k : Fin (q+1)) (i j : Fin q) (a b c l : ℝ) (A : Mat (q+1))

def coldTrace (k : Fin (q+1)) (A : Mat (q+1)) :=
  ∑ i, A (k.succAbove i) (k.succAbove i)

theorem transfer_hh :
    transfer k a b c l A k k = (q:ℝ)⁻¹*a*c*coldTrace k A := by
  simp only [transfer,Matrix.of_apply,hot_right,hot_left,Fintype.expect_eq_sum_div_card,
    Fintype.card_fin,coldTrace,div_eq_inv_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem transfer_hc :
    transfer k a b c l A k (k.succAbove j) =
      -(q:ℝ)⁻¹*a*l*A (k.succAbove j) k := by
  simp only [transfer,Matrix.of_apply,cold_right,hot_left]
  rw [show (fun u => -l*axis k u (k.succAbove j)*(a*A (k.succAbove u) k)) =
    (fun u => axis k u (k.succAbove j)*(-l*(a*A (k.succAbove u) k))) by ext; ring,
    axis_pick k j (fun u => -l*(a*A (k.succAbove u) k))]
  ring

theorem transfer_ch :
    transfer k a b c l A (k.succAbove i) k =
      -(q:ℝ)⁻¹*b*c*A k (k.succAbove i) := by
  simp only [transfer,Matrix.of_apply,hot_right,cold_left]
  rw [show (fun u => c*(-b*axis k u (k.succAbove i)*A k (k.succAbove u))) =
    (fun u => axis k u (k.succAbove i)*(c*(-b*A k (k.succAbove u)))) by ext; ring,
    axis_pick k i (fun u => c*(-b*A k (k.succAbove u)))]
  ring

theorem transfer_cc :
    transfer k a b c l A (k.succAbove i) (k.succAbove j) =
      (q:ℝ)⁻¹*b*l*A k k*(if i=j then 1 else 0) := by
  simp only [transfer,Matrix.of_apply,cold_right,cold_left]
  rw [show (fun u => -l*axis k u (k.succAbove j)*(-b*axis k u (k.succAbove i)*A k k)) =
    (fun u => (axis k u (k.succAbove i)*axis k u (k.succAbove j))*(b*l*A k k)) by ext; ring,
    ← Finset.expect_mul,axis_pick k i (fun u => axis k u (k.succAbove j)),at_cold]
  simp only [eq_comm]
  ring

#print axioms transfer_cc

end SingleAxis
end
end Landau.Sharp
