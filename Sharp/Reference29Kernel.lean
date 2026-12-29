module
public import Sharp.Recursion29Shadow
public import Sharp.Recursion29Marked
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

abbrev Parameters (d : ℕ) := Space d × Mat d

def shear (k : Fin d) (v : Space d) := (1 : Mat d) + vecMulVec (e k) v

def heat (k : Fin d) (l r : ℝ) := Hinge.diag k (2*r+l/(1+beta d)) 1

def transition (k : Fin d) (b l r θ : ℝ) (u : Space d) (X : Parameters d) : Parameters d :=
  let M := shear k (θ • u)
  (M *ᵥ X.1 - (θ*b) • u, Hinge.carry M X.2 + θ^2 • heat k l r)

def step (k : Fin d) (g : Grid T) (b l : ℝ) (i : ℕ) (s : Sign d) :=
  transition k b l (node d g i) (root d g i) (Roll.unit k s)

def path (k : Fin d) (x : Space d) (δ : ℝ) (g : Grid T) (σ : Word g.size (Sign d)) :=
  Branch.run (coldAt δ T k x,(0 : Mat d)) (step k g (hotAt δ T k x) (δ/scale T)) σ

def injection (k : Fin d) (g : Grid T) (w : ℕ → Space d) (σ : Word g.size (Sign d))
    (i : ℕ) :=
  if hi : i < g.size then root d g i * (Roll.unit k (σ ⟨i,hi⟩) ⬝ᵥ w i) else 0

def signal (k : Fin d) (g : Grid T) (w : ℕ → Space d) (σ : Word g.size (Sign d)) (i : ℕ) :=
  ∑ j ∈ Finset.range i, injection k g w σ j

theorem motion (k : Fin d) (u : Space d) (θ l r : ℝ) :
    Hinge.motion k u (initial d l r) θ = shear k (θ • u) := by
  have he : Recursion.P k (initial d l r) u = vecMulVec (e k) u := by
    simp [Recursion.P,Recursion.swing,initial]
  rw [Recursion.motion_split,Recursion.delta,he,Recursion.initial_Q,smul_zero,add_zero,shear]
  congr 1
  ext i j
  simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  ring

def state (h : ℝ) (X : Parameters d) := pack 1 h X.1 0 X.2 0

theorem next_eq (k : Fin d) (b l r θ h : ℝ) (z u : Space d) (X : Parameters d) :
    Recursion.update k b (initial d l r) 0 θ z u (state h X) =
      state (h+θ*(u ⬝ᵥ z)) (transition k b l r θ u X) := by
  rw [state,Recursion.step_without_slope,motion,Recursion.deposit_split]
  simp only [Hinge.shift,initial,mul_zero,zero_mul,zero_smul,mul_one,zero_add,
    state,transition,sub_eq_add_neg]
  rfl

#print axioms next_eq

end Reference
end
end Landau.Sharp
