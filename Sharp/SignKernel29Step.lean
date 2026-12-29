module
public import Sharp.SignKernel29Mark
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

theorem label_step (k : Fin d) (b θ : ℝ) (z : Space d)
    (L : Label d) (hL : Valid L.2) (ha : 0 ≤ 2*r+l/(1+beta d))
    (a : Slots (Slot d) n) :
    (𝔼 σ, atLabel (next k b l z r θ σ L) (fun X => atWord n X a)) =
      atLabel L (fun X => ∑ u : Sample d n, mass d n u *
        atWord n (Increment.update k b l z r θ (signs k n u) X) a) := by
  let F := fun (σ : Sign d) (v : Node d n) (y : Space d) =>
    word a (L.1+θ*(Roll.unit k σ ⬝ᵥ z)) (addHeat k b l r θ (Roll.unit k σ) v.val y)
  have hf (u : Sample d n) : Poly n (F u.1 u.2) :=
    Increment.previous_poly k b l r θ (Roll.unit k u.1) u.2.val (word_poly a _)
  have he : atLabel L (fun X => ∑ u : Sample d n, mass d n u *
        atWord n (Increment.update k b l z r θ (signs k n u) X) a) =
      𝔼 σ, ∑ v, weight d n v * (read L.2).eval (F σ v) := by
    simp only [atLabel,signs,Increment.pack_step]
    exact (Seed.lin_comb (read L.2) (mass d n) (F:=fun u => F u.1 u.2) hf).trans
      (Increment.sign_formula n (fun σ v => (read L.2).eval (F σ v)))
  rw [he]
  refine Finset.expect_congr rfl fun σ _ => ?_
  exact hL.average k b θ (Roll.unit k σ) ha (word_poly a (L.1+θ*(Roll.unit k σ ⬝ᵥ z)))

theorem runs (hd : 2 ≤ d) (hl : 0 ≤ l) (k : Fin d) (n : ℕ)
    (b : ℝ) (z x : Space d) (g : Grid 1) :
    Increment.Runs n k b l z (mass d n) (signs k n) g (run k b l z x g) x := by
  refine ⟨initial _ _ _ _ _ _ _,fun i _ => respects _ _ _ _ _ _ _ i,?_⟩
  intro i hi a
  have h := Branch.step_average ((0,x,0) : Label d) (step k b l z g) hi
    (fun L => atLabel L (fun X => atWord n X a))
  refine h.trans (Finset.expect_congr rfl fun σ _ => ?_)
  exact label_step k b _ z _ (chain_valid hd hl k b z x g σ hi.le)
    (temp_nonneg hd hl (g.mem hi.le).1) a

#print axioms label_step
#print axioms runs

end SignKernel
end
end Landau.Sharp
