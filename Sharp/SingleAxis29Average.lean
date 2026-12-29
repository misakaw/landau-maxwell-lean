module
public import Sharp.Recursion29Coeffs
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

def axis (k : Fin (q+1)) (a : Fin q) := e (k.succAbove a)

theorem at_hot (k : Fin (q+1)) (a : Fin q) : axis k a k = 0 := by
  simp [axis,e,Fin.succAbove_ne]

theorem at_cold (k : Fin (q+1)) (a i : Fin q) :
    axis k a (k.succAbove i) = if i=a then 1 else 0 := by
  simp [axis,e,(Fin.succAbove_right_injective (p:=k)).eq_iff,eq_comm]

theorem pair (hd : 1 ≤ q) (k i j : Fin (q+1)) :
    (𝔼 σ, Roll.unit k σ i * Roll.unit k σ j) =
    𝔼 a, axis k a i * axis k a j := by
  have he := Hinge.pull_pair (show 2 ≤ q+1 by omega) (Hinge.Fixed.one k) i j
  simp only [Hinge.pull,Matrix.transpose_one,Matrix.one_mulVec] at he
  rw [he,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  rcases Fin.eq_self_or_eq_succAbove k i with rfl|⟨a,rfl⟩
  · simp [Hinge.split,at_hot]
  rcases Fin.eq_self_or_eq_succAbove k j with rfl|⟨b,rfl⟩
  · simp [Fin.succAbove_ne,at_hot]
  by_cases h : a=b
  · subst b
    simp [at_cold,Hinge.split,Fin.succAbove_ne,order]
  have hn : k.succAbove a ≠ k.succAbove b := (Fin.succAbove_right_injective (p:=k)).ne h
  simp [at_cold,hn,h]

def Exact (k : Fin (q+1)) (F : Space (q+1) → ℝ) :=
  (𝔼 σ, F (Roll.unit k σ)) = 𝔼 a, F (axis k a)

variable {α : Type*}
theorem Exact.const [NeZero q] (k : Fin (q+1)) (c : ℝ) : Exact k (fun _ => c) := by
  simp [Exact]

theorem Exact.plus (hf : Exact k F) (hg : Exact k G) :
    Exact k (fun x => F x+G x) := by
  unfold Exact at *
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,hf,hg]

theorem Exact.left (hf : Exact k F) (c : ℝ) : Exact k (fun x => c*F x) := by
  unfold Exact at *
  rw [← Finset.mul_expect,← Finset.mul_expect,hf]

theorem Exact.right (hf : Exact k F) (c : ℝ) : Exact k (fun x => F x*c) := by
  simpa only [mul_comm c] using hf.left c

theorem Exact.sum [Fintype α] {h : Space (q+1) → α → ℝ}
    (hh : ∀ i, Exact k (fun x => h x i)) :
    Exact k (fun x => ∑ i, h x i) := by
  unfold Exact at *
  rw [Finset.expect_sum_comm,Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun i _ => hh i

theorem exact_pair (hd : 1 ≤ q) (hf : Linear F) (hg : Linear G) (k : Fin (q+1)) :
    Exact k (fun u => F u * G u) := by
  unfold Exact at *
  have hx (u : Space (q+1)) :
      F u * G u = ∑ i, ∑ j, (F (basis i)*G (basis j)) * (u i*u j) := by
    rw [hf.expand u,hg.expand u,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hx,Finset.expect_sum_comm,← Finset.mul_expect,pair hd]


#print axioms exact_pair

end SingleAxis
end
end Landau.Sharp
