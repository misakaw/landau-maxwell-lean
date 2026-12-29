module
public import Sharp.SingleAxis29Rotate
public import Sharp.SingleAxis29Clean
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
variable {q : ℕ} {k i j : Fin (q+1)} {A B : Mat (q+1)} {x u : Space (q+1)}
  {F G : Space (q+1) → ℝ} {w v : Coefs} {a θ : ℝ}
open Dual.SplitHeat.BeamModel (beta)
open Intrinsic (entries variation)
open Recursion (P Pdot Q Qdot source first second mean cov velocity rate pack)
variable {l ξ r b c : ℝ} {Z : State (q+1)}
def Vanish (M : Fin q → Mat (q+1)) :=
  ∀ i j, (𝔼 u, M u i j) = 0

variable {M : Fin q → Mat (q+1)}

theorem Vanish.vec (h : Vanish M) (x : Space (q+1)) (i : Fin (q+1)) :
    (𝔼 u, (M u *ᵥ x) i) = 0 := by
  unfold Vanish at h
  simp only [Matrix.mulVec,dotProduct,Finset.expect_sum_comm,← Finset.expect_mul,h,
    zero_mul,Finset.sum_const_zero]

theorem Vanish.pair (h : Vanish M) (A : Mat (q+1)) (i j : Fin (q+1)) :
    (𝔼 u, Recursion.pair (M u) A i j) = 0 := by
  unfold Vanish at h
  simp only [Recursion.pair,Matrix.mul_apply,Matrix.add_apply,Matrix.transpose_apply,
    Finset.expect_add_distrib,Finset.expect_sum_comm,← Finset.expect_mul,← Finset.mul_expect,
    h,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]

variable [NeZero q]
theorem bend_vanish (h : a+(q:ℝ)⁻¹*b = 0) (k : Fin (q+1)) :
    Vanish (fun u => Recursion.bend k (axis k u) 0 a b) := by
  intro i j
  simp only [Recursion.bend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,Finset.expect_add_distrib,← Finset.mul_expect,axis_square,
    Fintype.expect_const]
  by_cases hi : i=j
  · subst j
    by_cases hk : i=k
    · simp [hk,diag,Hinge.split]
    simpa [diag,Hinge.split,hk,mul_comm b] using h
  simp [diag,hi]

theorem Clean.vanish (h : Clean q w v) (k : Fin (q+1)) :
    Vanish (fun u => Q k w (axis k u)) ∧ Vanish (fun u => Qdot k w v (axis k u)) := by
  simp_rw [fun u => (h.back k u).1,fun u => (h.back k u).2]
  exact ⟨bend_vanish h.center _,bend_vanish h.dCenter _⟩

def transfer (k : Fin (q+1)) (a b c l : ℝ) (A : Mat (q+1)) : Mat (q+1) :=
  Matrix.of fun i j => 𝔼 u,
    (swing k (axis k u) a b*A*(swing k (axis k u) c l)ᵀ) i j

theorem Clean.formula (h : Clean q w v) (k : Fin (q+1)) (a : ℝ) (Z : State (q+1)) :
    drift k a w v Z =
      pack 0 0 0 0
        (transfer k (w .hot) (w .width) (w .hot) (w .width) (cov Z) + Z .one • source k w)
        (transfer k (v .hot) (v .width) (w .hot) (w .width) (cov Z) +
          transfer k (w .hot) (w .width) (w .hot) (w .width) (rate Z) +
          transfer k (w .hot) (w .width) (v .hot) (v .width) (cov Z) + Z .one • source k v) := by
  obtain ⟨hq,hs⟩ := h.vanish k
  funext i
  cases i <;>
    simp only [drift,second,pack,Recursion.delta,Recursion.deltaDot,zero_smul,add_zero,
      Recursion.bias,h.bias,h.dBias,zero_mul,smul_zero,Pi.add_apply,Pi.zero_apply,
      Matrix.add_apply,Finset.expect_add_distrib,Fintype.expect_const,hq.vec,hs.vec,
      hq.pair,hs.pair,zero_add,carry,pushed,add_mul,transfer,Matrix.of_apply,
      fun u => (h.front k u).1,fun u => (h.front k u).2]

#print axioms Clean.formula

end SingleAxis
end
end Landau.Sharp
