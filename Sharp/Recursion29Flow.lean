module
public import Sharp.Recursion29Agree
public import Sharp.Recursion29Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Flex (Mat)
open Roll (Sign)
open Hinge (Fixed pull)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ}
open March (Grid)
open Branch (Word)
open Roll (Pair)
open Hinge (course course_fixed node root)
variable {T r : ℝ} {G : ℕ → Grid T}
    {C : ∀ n, Word (G n).size (Pair d)}
    {φ i₀ : ℕ → ℕ}
variable {ξ δ : ℝ} {a : ℕ → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Hinge (Coefs atStep stepSlope gain relative_mem)
open Intrinsic (entries variation initial)
variable {v : ℝ} {z : Space d} {θ : ℝ}
open Vista (hotAt coldAt)
open Hinge (direction position covariance dotPosition dotCovariance signal signalStep
    moves dotMoves shifts dotShifts heats dotHeats pushed)
variable {g : Grid T} {c : Word g.size (Pair d)} {σ : Word g.size (Sign d)}
    {D : MeshData d} {L : EdgeData d} {b : ℝ} {n i₁ : ℕ}

abbrev Tensor (d n : ℕ) := Row (Slots (Index d) n)

def field (n : ℕ) (k : Fin d) (b : ℝ) (D : Data d) : Tensor d n →L[ℝ] Tensor d n :=
  infinitesimal n k (leading k b D) (trailing k b D)

def flow (n : ℕ) (k : Fin d) (b T δ ξ r : ℝ) :=
  field n k b (positiveAt d T δ ξ r)

theorem infinitesimal_cont [Fintype ι] [DecidableEq ι] {Y : Type*} [TopologicalSpace Y]
    (n : ℕ) (k : Fin d) (P Q : Y → Field d ι)
    (hp : Continuous (fun z : Y × Space d => P z.1 z.2))
    (hq : Continuous (fun z : Y × Space d => Q z.1 z.2)) :
    Continuous (fun t => infinitesimal n k (P t) (Q t)) := by
  have hs {R : Y → Field d ι} (h : Continuous (fun z : Y × Space d => R z.1 z.2))
      (u : Sign d) (i j : ι) : Continuous (fun t => sample k 1 (R t) u i j) := by
    have hh : Continuous (fun t : Y => (t,pull k 1 u)) := continuous_id.prodMk continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp (h.comp hh))
  have hc := Loom.coeff_cont n (uniform (Sign d))
    (R:=fun t => sample k 1 (P t)) (S:=fun t => sample k 1 (Q t)) (z:=fun _ => 0)
    (hs (R:=P) hp) (hs (R:=Q) hq) continuous_const
  simp only [Loom.coeff_zero] at hc
  exact Loom.action.continuous.comp hc

theorem field_cont (n : ℕ) (k : Fin d) (b : ℝ) : Continuous (field n k b) :=
  infinitesimal_cont n k (leading k b) (trailing k b) (leading_cont k b) (trailing_cont k b)

theorem positive_cont (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    ContinuousAt (positiveAt d T δ ξ) r := by
  have hp : ContinuousAt (fun t : ℝ => (ξ,t,(0:ℝ))) r := by fun_prop
  have hv := Intrinsic.zero_valid (show ξ ∈ Ico (0:ℝ) 1 from ⟨hξ.1.le,hξ.2⟩) hr
  have h := Intrinsic.component_diff (p:=(ξ,r,0)) hd (relative_mem hT hδ) hv hξ.1
  have he : ContinuousAt (fun t => entries d (δ/scale T) ξ t 0) r :=
    continuousAt_pi.mpr fun j => (h j).continuousAt.comp (f:=fun t : ℝ => (ξ,t,(0:ℝ))) hp
  have hs : ContinuousAt (fun t => variation d (δ/scale T) ξ t 0) r :=
    continuousAt_pi.mpr fun j => (Intrinsic.partial_cont (h j)).comp (f:=fun t : ℝ => (ξ,t,(0:ℝ))) hp
  exact continuousAt_const.prodMk (he.prodMk (hs.prodMk continuousAt_const))

theorem flow_cont (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (n : ℕ) (k : Fin d) (b : ℝ) :
    ContinuousOn (flow n k b T δ ξ) (Icc 0 1) :=
  fun _ hr => ((field_cont n k b).continuousAt.comp
    (positive_cont hd hT hδ hξ hr)).continuousWithinAt

#print axioms field_cont
#print axioms flow_cont

end Recursion
end
end Landau.Sharp
