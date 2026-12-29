module
public import Sharp.Hinge29Compact
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Orientation
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Roll (Sign Pair cold blade turn coldAngle)
open March (Grid)
open BeamModel (beta)
open Branch (Word)
open Hinge (course course_fixed Fixed)
open Flex (Mat)
open scoped BigOperators Matrix
variable {T h t α : ℝ} {k i j : Fin d} {x u z : Space d}
    {g : Grid T} {n : ℕ} {G : ℕ → Grid T}

def cross (k : Fin d) (x z : Space d) (p : Pair d) :=
  (cold k p.1 p.2 *ᵥ x) ⬝ᵥ z

def second (k : Fin d) (x z : Space d) (p : Pair d) :=
  ((cold k p.1 p.2 * cold k p.1 p.2) *ᵥ x) ⬝ᵥ z

theorem op_eq (p q : ℝ) : MulOpposite.op p • q = q*p := rfl

theorem cross_eq (hx : x k = 0) (hz : z k = 0) (i j : Fin d) :
    cross k x z (i,j) = x i*z j - x j*z i := by
  by_cases hi : i=k
  · simp [cross,cold,hi,hx,hz]
  by_cases hj : j=k
  · simp [cross,cold,hj,hx,hz]
  simp only [cross,cold,hi,hj,or_self,ite_false,blade,Matrix.sub_mulVec,
    Matrix.vecMulVec_mulVec,Roll.basis_dot,sub_dotProduct,smul_dotProduct,op_eq]
  ring

def entry (k : Fin d) (v : Space d) (i j : Fin d) :=
  -v i - v j + (if i=j then 2*v i else 0) +
    (if i=k then v j else 0) + (if j=k then v i else 0)

theorem second_eq (hx : x k = 0) (z : Space d) (i j : Fin d) :
    second k x z (i,j) = entry k (fun r => x r * z r) i j := by
  by_cases hi : i=k
  · subst i
    by_cases hj : j=k
    · simp [second,cold,entry,hj,hx]
    simp [second,cold,entry,hj,Ne.symm hj,hx]
  by_cases hj : j=k
  · subst j
    simp [second,cold,entry,hi,hx]
  by_cases hij : i=j
  · subst j
    simp [second,cold,blade,entry,hi]
    ring
  have h₁ : e j ⬝ᵥ e j = 1 := by rw [Roll.basis_dot];simp [e]
  have h₂ : e i ⬝ᵥ e i = 1 := by rw [Roll.basis_dot];simp [e]
  have h₃ : e j ⬝ᵥ e i = 0 := by rw [Roll.basis_dot];simp [e,hij]
  simp only [second,cold,hi,hj,or_self,ite_false,Roll.blade_sq h₁ h₂ h₃,
    Matrix.neg_mulVec,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Roll.basis_dot,
    neg_dotProduct,add_dotProduct,smul_dotProduct,op_eq,entry,hij]
  ring

theorem swapped (k : Fin d) (x z : Space d) (p : Pair d) :
    cross k x z p.swap = -cross k x z p ∧ second k x z p.swap = second k x z p := by
  have hh := Roll.cold_skew k p.1 p.2
  simp only [cross,second,Prod.fst_swap,Prod.snd_swap,hh,Matrix.neg_mulVec,neg_dotProduct,
    neg_mul_neg,and_self]

#print axioms cross_eq
#print axioms second_eq
#print axioms swapped

end Orientation
end
end Landau.Sharp
