module
public import Sharp.SignKernel29Mark
public import Sharp.Reference29Collapse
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
open Increment (view)
open Vista (hotAt coldAt)
open Reference (signal path injection plain biased)
open Moment (Statistic Represents)
variable {T δ : ℝ} {G : Grid T} {F : Statistic d}

def physical (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d) (x : Space d) (δ : ℝ)
    (z : Space d) (G : Grid T) :=
  run k (hotAt δ T k x) (δ/scale T) z (coldAt δ T k x) (Intrinsic.grid hd hT G) G.size

theorem identify (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d) (x : Space d) (δ : ℝ)
    (z : Space d) (G : Grid T) (σ : Word G.size (Sign d)) (hi : N ≤ G.size) :
    chain k (hotAt δ T k x) (δ/scale T) z (coldAt δ T k x) (Intrinsic.grid hd hT G) σ N =
      (signal k G (fun _ => z) σ N,path k x δ G σ N) := by
  induction N with
  | zero =>
    rw [Reference.signal,Finset.range_zero,Finset.sum_empty]
    rfl
  | succ i ih =>
    have hu : i < G.size := hi
    have hh := ih hu.le
    let f := step k (hotAt δ T k x) (δ/scale T) z (Intrinsic.grid hd hT G)
    have h := Branch.succ ((0,coldAt δ T k x,0) : Label d) f σ hu
    refine h.trans ((congrArg (f i (σ ⟨i,hu⟩)) hh).trans ?_)
    unfold path
    rw [Branch.succ _ _ _ hu,Reference.signal,Reference.signal,
      Finset.sum_range_succ,injection,dite_eq_left hu]
    rfl

theorem physical_plain (hd : 4 ≤ d) (hT : 0 < T) (hl : 0 ≤ δ/scale T)
    (k : Fin d) (x z : Space d) (G : Grid T) (hf : Represents F p) :
    physical hd hT k x δ z G (fun X => p (view X)) = plain k x δ G F := by
  unfold physical run plain
  refine Finset.expect_congr rfl fun σ _ => ?_
  have hw := (chain_valid (N:=G.size) (show 2 ≤ d by omega) hl k (hotAt δ T k x) z
    (coldAt δ T k x) (Intrinsic.grid hd hT G) σ le_rfl).wick
  rw [identify hd hT _ _ _ _ G σ (N:=G.size) le_rfl] at hw ⊢
  exact (hf.value hw).symm

theorem physical_biased (hd : 4 ≤ d) (hT : 0 < T) (hl : 0 ≤ δ/scale T)
    (k : Fin d) (x z : Space d) (G : Grid T) (hf : Represents F p) (hp : Poly n p) :
    physical hd hT k x δ z G (fun X => X (some none)*p (view X)) =
      biased k x δ G (fun _ => z) F := by
  unfold physical run biased
  refine Finset.expect_congr rfl fun σ _ => ?_
  have hw := (chain_valid (N:=G.size) (show 2 ≤ d by omega) hl k (hotAt δ T k x) z
    (coldAt δ T k x) (Intrinsic.grid hd hT G) σ le_rfl).wick
  rw [identify hd hT _ _ _ _ G σ (N:=G.size) le_rfl] at hw ⊢
  change (read (path k x δ G σ G.size)).eval
    (fun y => signal k G (fun _ => z) σ G.size*p y) =
    signal k G (fun _ => z) σ G.size * F (path k x δ G σ G.size).1 (path k x δ G σ G.size).2
  rw [March.Readout.mul _ hp,hf.value hw]

#print axioms identify
#print axioms physical_plain
#print axioms physical_biased

end SignKernel
end
end Landau.Sharp
