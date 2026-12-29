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
variable {q : ℕ} {k i j : Fin (q+1)} {A B : Mat (q+1)} {x u : Space (q+1)}
  {F G : Space (q+1) → ℝ} {w v : Coefs} {a θ : ℝ}
open Recursion (P Q Pdot Qdot swing_linear mean cov velocity rate second delta deltaDot source)
variable {α : Type*}

def QuadMat (k : Fin (q+1)) (L : Space (q+1) → Mat (q+1)) := ∀ i j, Exact k (fun u => L u i j)

variable {L R : Space (q+1) → Mat (q+1)}

theorem bend_exact [NeZero q] (hd : 1 ≤ q) (k : Fin (q+1)) (a b c : ℝ) :
    QuadMat k (fun u => Recursion.bend k u a b c) :=
  fun i j => (Exact.const k (diag k a b i j)).plus
    ((exact_pair hd (Linear.coord i) (Linear.coord j) k).left c)

theorem QuadMat.const [NeZero q] (k : Fin (q+1)) (A : Mat (q+1)) : QuadMat k (fun _ => A) :=
  fun _ _ => Exact.const _ _

theorem QuadMat.add (hL : QuadMat k L) (hR : QuadMat k R) :
    QuadMat k (fun u => L u+R u) := fun i j => (hL i j).plus (hR i j)

theorem QuadMat.vec (hL : QuadMat k L) (x : Space (q+1)) (i : Fin (q+1)) :
    Exact k (fun u => (L u *ᵥ x) i) :=
  Exact.sum (h:=fun u j => L u i j * x j) fun j => (hL i j).right _

theorem QuadMat.pair (hL : QuadMat k L) (A : Mat (q+1)) :
    QuadMat k (fun u => Recursion.pair (L u) A) := by
  intro i j
  simp only [Recursion.pair,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact (Exact.sum (h:=fun u l => L u i l * A l j) (fun l => (hL i l).right _)).plus
    (Exact.sum (h:=fun u l => A i l * L u j l) (fun l => (hL j l).left _))

theorem sandwich (hd : 1 ≤ q) (k : Fin (q+1)) (hL : LinMat L) (hR : LinMat R)
    (A : Mat (q+1)) :
    QuadMat k (fun u => L u * A * (R u)ᵀ) := by
  intro i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  refine Exact.sum (h:=fun u l => (∑ b, L u i b * A b l) * R u j l) fun l => ?_
  exact exact_pair hd (Linear.sum (h:=fun u b => L u i b * A b l)
    (fun b => (hL i b).right _)) (hR j l) k

theorem carry_dot (hd : 1 ≤ q) (k : Fin (q+1)) (hL : LinMat L) (hR : LinMat R)
    (C B : Mat (q+1)) :
    QuadMat k (fun u => Hinge.pushed (L u) (R u) C B) := by
  simp only [Hinge.pushed,add_mul]
  exact ((sandwich hd k hR hL C).add (sandwich hd k hL hL B)).add
    (sandwich hd k hL hR C)

theorem second_exact [NeZero q] (hd : 1 ≤ q) (k : Fin (q+1)) (a : ℝ) (w v : Coefs)
    (X : State (q+1)) (i : Index (q+1)) :
    Exact k (fun u => second k a w v 0 u X i) := by
  have hp : LinMat (P k w) := swing_linear k _ _
  have hr : LinMat (Pdot k w v) := swing_linear k _ _
  have hq : QuadMat k (Q k w) := bend_exact hd k _ _ _
  have hs : QuadMat k (Qdot k w v) := bend_exact hd k _ _ _
  simp only [second,delta,deltaDot,zero_smul,add_zero]
  cases i with
  | one => exact Exact.const _ _
  | signal => exact Exact.const _ _
  | pos i => exact (hq.vec (mean X) i).plus (Exact.const _ _)
  | vel i => exact ((hs.vec (mean X) i).plus
      (hq.vec (velocity X) i)).plus (Exact.const _ _)
  | cov i j =>
    exact (((hq.pair (cov X)).add
      (sandwich hd k hp hp (cov X))).add (QuadMat.const k (X .one • source k w))) i j
  | rate i j =>
    exact ((((hs.pair (cov X)).add (hq.pair (rate X))).add
      (carry_dot hd k hp hr (cov X) (rate X))).add
        (QuadMat.const k (X .one • source k v))) i j


#print axioms second_exact

end SingleAxis
end
end Landau.Sharp
