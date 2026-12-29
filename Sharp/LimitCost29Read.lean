module
public import Sharp.LimitCost29Precision
public import Sharp.Recursion29State
public import Sharp.Moment29Rule
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LimitCost
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Flex (Mat)
open Arch (units time amount)
open Keel (low high)
open Hinge (precision adjusted corrected split)
open scoped Matrix BigOperators
variable {T ξ δ a b v : ℝ} {k i j : Fin d} {x : Space d}
open Moment (Series Read Test Computes combine)
open Recursion (Index State mean velocity cov rate)
abbrev Book (d : ℕ) := Series (Index d)
abbrev Price (d : ℕ) := Read (Index d)

def coord (i : Index d) : Price d := fun V => V 1 (fun _ => i)

def unit (d : ℕ) : Price d := fun V => V 0 Fin.elim0

def vel (k : Fin d) (a b : ℝ) (i : Fin d) : Price d :=
  fun V => coord (.vel i) V - split k a b i * coord (.pos i) V

def residual (k : Fin d) (a b : ℝ) (i j : Fin d) : Price d :=
  fun V => coord (.rate i j) V - (split k a b i + split k a b j) * coord (.cov i j) V

def kernel (k : Fin d) (T δ ξ : ℝ) (i j : Fin d) : Price d :=
  fun V => intercept k T δ ξ i j * unit d V - slope k T δ ξ i j * coord (.cov i j) V

theorem vel_read (ξ : ℝ) (k : Fin d) (a b : ℝ) (i : Fin d) :
    Computes ξ (fun _ X => adjusted k a b (mean X) (velocity X) i) (vel k a b i) := by
  simp only [adjust]
  exact (Computes.coord ξ (Index.vel i)).minus
    ((Computes.coord ξ (Index.pos i)).left (split k a b i))

theorem residual_read (ξ : ℝ) (k : Fin d) (a b : ℝ) (i j : Fin d) :
    Computes ξ (fun _ X => corrected k a b (cov X) (rate X) i j) (residual k a b i j) := by
  simp only [Hinge.corrected_entry]
  exact (Computes.coord ξ (Index.rate i j)).minus
    ((Computes.coord ξ (Index.cov i j)).left (split k a b i + split k a b j))

theorem kernel_read (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10) (k i j : Fin d) :
    Computes ξ (fun t X => precision k T δ t (cov X) i j) (kernel k T δ ξ i j) := by
  simp only [entry]
  exact (Computes.scalar (ι:=Index d) (intercept_cont hd hT hδ hξ hy k i j)).minus
    ((Computes.coord ξ (Index.cov i j)).weight (slope_cont hd hT hδ hξ hy k i j))

#print axioms vel_read
#print axioms residual_read
#print axioms kernel_read

end LimitCost
end
end Landau.Sharp
