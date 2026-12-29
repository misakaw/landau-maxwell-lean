module
public import Sharp.Reference29Kernel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Reference
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Roll (Sign Pair)
open Branch (Word)
open March (Grid)
open Vista (hotAt coldAt)
open Flex (Mat)
open Hinge (node root course)
open Intrinsic (initial)
open Recursion (Index State mean cov pack shadow model tilt)
open Matrix (vecMulVec)
open BeamModel (beta)
open scoped BigOperators Matrix
variable {T δ l b r θ : ℝ} {k i j : Fin d} {x u z : Space d}
    {g : Grid T} {σ : Word g.size (Sign d)} {n : ℕ} {w : ℕ → Space d}

theorem shadow_eq (k : Fin d) (g : Grid T) (x : Space d) (δ : ℝ) (w : ℕ → Space d)
    (σ : Word g.size (Sign d)) (hn : n ≤ g.size) :
    shadow k g x δ w σ n = state (signal k g w σ n) (path k x δ g σ n) := by
  induction n with
  | zero =>
    rw [signal,Finset.range_zero,Finset.sum_empty]
    rfl
  | succ i ih =>
    have hi : i < g.size := hn
    have hh := ih hi.le
    unfold Recursion.shadow path at hh ⊢
    rw [Branch.succ _ _ _ hi,Branch.succ _ _ _ hi,hh,Recursion.euler,next_eq,
      signal,signal,Finset.sum_range_succ,injection,dite_eq_left hi]
    rfl

theorem model_eq (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (x : Space d) (δ : ℝ) (σ : Word g.size (Sign d)) :
    model k g c x δ σ g.size =
      state (signal k g (tilt k g c x) σ g.size) (path k x δ g σ g.size) :=
  shadow_eq _ _ _ _ _ _ le_rfl

theorem cold_injection (k : Fin d) (x : Space d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (hi : n < g.size) :
    injection k g (tilt k g c x) σ n =
      root d g n * Hinge.gain d T (node d g n) 0 *
        ((course k g c (n+1) *ᵥ Roll.unit k (σ ⟨n,hi⟩)) ⬝ᵥ x) := by
  rw [injection,dite_eq_left hi,Recursion.tilt,dotProduct_smul,smul_eq_mul,
    Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.transpose_transpose,mul_assoc]

#print axioms shadow_eq
#print axioms model_eq
#print axioms cold_injection

end Reference
end
end Landau.Sharp
