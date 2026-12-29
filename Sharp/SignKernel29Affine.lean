module
public import Sharp.Reference29Kernel
public import Sharp.Increment29State
public import Sharp.Quadrature29Normal
public import Sharp.WickSum29Wick
public import Sharp.Moment29Push
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace SignKernel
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
    {x u z : Space d}
open Increment (pack State addHeat temperature diffusion drift)
open Seed (Wick)
open March (Readout)
open Reference (shear transition Parameters)
open Quadrature (standard)
open Moment (image affine)
variable {X : Parameters d} {U : Readout d} {p : Space d → ℝ} {s : ℝ}

def bath (k : Fin d) (l r θ : ℝ) := θ • Matrix.diagonal (temperature k l r)

def carried (k : Fin d) (b θ : ℝ) (u : Space d) (U : Readout d) :=
  image U (-((θ*b) • u)) (shear k (θ • u))

def kernel (k : Fin d) (b l r θ : ℝ) (u : Space d) (U : Readout d) :=
  WickSum.combine (carried k b θ u U) (image (standard d) 0 (bath k l r θ))

theorem pitch (k : Fin d) (b θ : ℝ) (u x : Space d) :
    affine (-((θ*b) • u)) (shear k (θ • u)) x = x + θ • Increment.drift k b u x := by
  simp only [affine,shear,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec,
    smul_dotProduct,smul_eq_mul]
  funext i
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Increment.drift]
  change -(θ*b*u i) + (x i+e k i*(θ*(u ⬝ᵥ x))) = _
  ring

theorem bathe (k : Fin d) (l r θ : ℝ) (v : Space d) :
    affine 0 (bath k l r θ) v = θ • Increment.diffusion k l r v := by
  rw [affine,bath,Matrix.smul_mulVec,zero_add]
  congr 1
  funext i
  simp [Matrix.mulVec_diagonal,Increment.diffusion]

theorem heat_matrix (k : Fin d) (θ : ℝ) (ha : 0 ≤ 2*r+l/(1+beta d)) :
    Hinge.carry (bath k l r θ) 1 = θ^2 • Reference.heat k l r := by
  rw [bath,Hinge.carry_scale,Hinge.carry,Matrix.diagonal_transpose,mul_one,
    Matrix.diagonal_mul_diagonal]
  unfold Reference.heat Hinge.diag
  congr 2
  funext i
  by_cases hi : i=k
  · simp [temperature,Hinge.split,hi,Real.mul_self_sqrt ha]
  simp [temperature,Hinge.split,hi]

theorem evaluation (k : Fin d) (b l r θ : ℝ) (u : Space d) (U : Readout d)
    (p : Space d → ℝ) :
    (kernel k b l r θ u U).eval p =
      U.eval (fun x => (standard d).eval (fun v => p (addHeat k b l r θ u v x))) := by
  rw [kernel,WickSum.combine_eq]
  simp only [carried,Moment.image,pitch,bathe,addHeat,smul_add,add_assoc]

theorem next_wick (k : Fin d) (b θ : ℝ) (u : Space d) (ha : 0 ≤ 2*r+l/(1+beta d))
    (hu : Wick U X.1 X.2) :
    Wick (kernel k b l r θ u U) (transition k b l r θ u X).1 (transition k b l r θ u X).2 := by
  have hc := Moment.wick_image hu (-((θ*b) • u)) (shear k (θ • u))
  have ht := Moment.wick_image (Quadrature.standard_wick d) 0 (bath k l r θ)
  have hx := WickSum.wick hc ht
  rw [heat_matrix k θ ha,show affine 0 (bath k l r θ) 0 = 0 by simp [affine],
    add_zero,affine,add_comm (-((θ*b) • u)),← sub_eq_add_neg] at hx
  exact hx

#print axioms next_wick
#print axioms evaluation

end SignKernel
end
end Landau.Sharp
