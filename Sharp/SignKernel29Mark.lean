module
public import Sharp.SignKernel29Choose
public import Sharp.Increment29Weights
public import Sharp.Increment29Evolution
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
open Quadrature (standard Node weight)
open Moment (image affine)
variable {X : Parameters d} {U : Readout d} {p : Space d → ℝ} {s : ℝ}
open Increment (word word_poly Sample mass signs Slot Functional project)
open Roll (Sign)
open Branch (Word)
variable {g : Grid 1} {N : ℕ}

abbrev Label (d : ℕ) := ℝ × Parameters d

def next (k : Fin d) (b l : ℝ) (z : Space d) (r θ : ℝ)
    (σ : Sign d) (L : Label d) : Label d :=
  (L.1+θ*(Roll.unit k σ ⬝ᵥ z), transition k b l r θ (Roll.unit k σ) L.2)

def step (k : Fin d) (b l : ℝ) (z : Space d) (g : Grid 1) (i : ℕ) :=
  next k b l z (g.time i) (Real.sqrt (g.dt i))

def chain (k : Fin d) (b l : ℝ) (z x : Space d) (g : Grid 1) (σ : Word g.size (Sign d)) :=
  Branch.run ((0,x,0) : Label d) (step k b l z g) σ

def atLabel (L : Label d) : Functional d :=
  fun f => (read L.2).eval (fun y => f (pack 1 L.1 y))

def run (k : Fin d) (b l : ℝ) (z x : Space d) (g : Grid 1) (i : ℕ) :
    Functional d :=
  fun f => 𝔼 σ, atLabel (chain k b l z x g σ i) f

theorem temp_nonneg (hd : 2 ≤ d) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    0 ≤ 2*r+l/(1+beta d) := by
  have hh := one_div_pos.mpr (order_pos hd)
  unfold beta
  positivity

theorem chain_valid (hd : 2 ≤ d) (hl : 0 ≤ l) (k : Fin d) (b : ℝ)
    (z x : Space d) (g : Grid 1) (σ : Word g.size (Sign d)) (hi : N ≤ g.size) :
    Valid (chain k b l z x g σ N).2 := by
  induction N with
  | zero => exact ⟨_,Seed.atom_wick x⟩
  | succ i ih =>
    have hu : i < g.size := hi
    rw [chain,Branch.succ _ _ _ hu,step,next]
    exact (ih hu.le).after _ _ _ _ (temp_nonneg hd hl (g.mem hu.le).1)

theorem atLabel_respects (n : ℕ) (L : Label d) : Loom.Respects n (atLabel L) := by
  intro c
  exact Seed.lin_comb _ c (F:=fun a => word a L.1) (fun _ => word_poly _ _)

theorem respects (n : ℕ) (k : Fin d) (b l : ℝ) (z x : Space d)
    (g : Grid 1) (i : ℕ) : Loom.Respects n (run k b l z x g i) := by
  have hh := Loom.Respects.sum (Z:=fun σ => atLabel (chain k b l z x g σ i))
    (fun _ => atLabel_respects n _) (Recursion.uniform (Word g.size (Sign d)))
  simp only [Recursion.uniform_formula] at hh
  exact hh

theorem initial (n : ℕ) (k : Fin d) (b l : ℝ) (z x : Space d) (g : Grid 1) :
    project n (run k b l z x g) 0 = atWord n (pack 1 0 x) := by
  funext a
  change (𝔼 _ : Word g.size (Sign d), (read (x,(0 : Mat d))).eval (word a 0)) = _
  rw [Fintype.expect_const,read_zero x (word_poly a 0)]
  rfl

#print axioms chain_valid
#print axioms respects
#print axioms initial

end SignKernel
end
end Landau.Sharp
