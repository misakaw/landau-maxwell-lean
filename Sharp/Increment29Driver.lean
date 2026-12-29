module
public import Sharp.Increment29Channels
public import Sharp.TangentAxes28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Increment
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Flex (Mat)
open BeamModel (beta)
open Loom (Row Table Slots atWord applyTo)
open Recursion (Linear basis)
open scoped Matrix BigOperators
variable {k i j : Fin d} {n m : ℕ} {r l b h θ : ℝ}
    {x u z : Space d} {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
open Tangent (angular cart)

abbrev size (d : ℕ) := Fintype.card (Axis d)

def number (d : ℕ) := Fintype.equivFin (Axis d)

def expand (x : Space (size d)) (a : Axis d) := x (number d a)

def vector (k : Fin d) : Channel d → Axis d → ℝ
  | .inl i => fun a => -Real.sqrt (beta d)*angular k i a
  | .inr i => cart i

def row (k : Fin d) (i : Channel d) : Space (size d) :=
  fun a => vector k i ((number d).symm a)

def drivers (k : Fin d) (x : Space (size d)) : Noise d :=
  fun i => row k i ⬝ᵥ x

theorem row_dot (k : Fin d) (i : Channel d) (x : Space (size d)) :
    row k i ⬝ᵥ x = Tangent.dot (vector k i) (expand x) := by
  symm
  refine Fintype.sum_equiv (number d) _ _ fun a => ?_
  simp [row,expand]

theorem turn_driver (k i : Fin d) (x : Space (size d)) :
    turn (drivers k x) i = -Real.sqrt (beta d)*Tangent.dot (angular k i) (expand x) := by
  simp only [turn,drivers,row_dot,vector,Tangent.dot,Finset.mul_sum,mul_assoc]

theorem heat_driver (k i : Fin d) (x : Space (size d)) :
    heat (drivers k x) i = expand x (.inl i) :=
  (row_dot k (.inr i) x).trans (Tangent.dot_cart i (expand x))

theorem gram_turn (hd : 2 ≤ d) (k i j : Fin d) :
    Tangent.dot (vector k (.inl i)) (vector k (.inl j)) =
      gram k (.inl i) (.inl j) := by
  have hh : 0 ≤ beta d := (one_div_pos.mpr (order_pos hd)).le
  have he : Tangent.dot (vector k (.inl i)) (vector k (.inl j)) =
      beta d * Tangent.dot (angular k i) (angular k j) := by
    simp only [Tangent.dot,vector,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_mul_mul_comm,neg_mul_neg,← sq,Real.sq_sqrt hh]
  rw [he]
  by_cases hi : i=k
  · subst i
    have hz : angular k k = 0 := by funext a;cases a <;> simp [angular]
    simp [hz,Tangent.dot,gram,Hinge.split]
  rw [Tangent.dot_angular _ hi]
  by_cases hj : i=j
  · simp [← hj,gram,Hinge.split,hi]
  simp [gram,hj,Ne.symm hj]

theorem vector_gram (hd : 2 ≤ d) (k : Fin d) (i j : Channel d) :
    Tangent.dot (vector k i) (vector k j) = gram k i j := by
  cases i <;> cases j
  · exact gram_turn hd _ _ _
  · simp only [vector,gram,Tangent.dot,mul_assoc,← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (Tangent.dot_angular_cart _ _ _)
  · rw [Tangent.dot_comm]
    simp only [vector,gram,Tangent.dot,mul_assoc,← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (Tangent.dot_angular_cart _ _ _)
  · simp only [vector,gram,Tangent.dot_cart_cart]
    simp only [eq_comm]

theorem row_gram (hd : 2 ≤ d) (k : Fin d) (i j : Channel d) :
    row k i ⬝ᵥ row k j = gram k i j := by
  rw [← vector_gram hd,row_dot]
  have he : expand (row k j) = vector k j := by
    funext a
    simp [expand,row]
  rw [he]

#print axioms row_gram

end Increment
end
end Landau.Sharp
