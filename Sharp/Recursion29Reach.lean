module
public import Sharp.Recursion29Equations
public import Sharp.Loom29Whole
public import Sharp.March29Trajectory
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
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

def solution (n : ℕ) (k : Fin d) (x : Space d) (T δ ξ : ℝ) : ℝ → Tensor d n :=
  March.trajectory (flow n k (hotAt δ T k x) T δ ξ) (starting n k x T δ)

theorem solution_spec (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (n : ℕ) (k : Fin d) (x : Space d) :
    let f := solution n k x T δ ξ
    Continuous f ∧ f 0 = starting n k x T δ ∧ ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt f (flow n k (hotAt δ T k x) T δ ξ t (f t)) t :=
  March.trajectory_spec (flow_cont hd hT hδ hξ n k _) (starting n k x T δ)

theorem reach (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hg : March.Fine G) (hξ : ξ ∈ Ioo (0:ℝ) 1) (ha : Tendsto a atTop (𝓝 ξ))
    (k : Fin d) (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (n : ℕ)
    (f : ℝ → Tensor d n) (hc : Continuous f) (hz : f 0 = starting n k x T δ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (flow n k (hotAt δ T k x) T δ ξ t (f t)) t) :
    Tendsto (fun m => jetMoment n k G C x δ a m (G m).size) atTop (𝓝 (f 1)) := by
  have hp := jet_paired hd hT hδ hg hξ ha k C x n
  exact Loom.Paired.whole (G:=fun m => Intrinsic.grid hd hT (G m))
    (A:=dynamics n hd hT k G C x δ a) (D:=flow n k (hotAt δ T k x) T δ ξ)
    (x:=jetMoment n k G C x δ a) hp (Intrinsic.fine hd hT hg)
    (Eventually.of_forall (jet_evolves hd hT k C x δ a n))
    (Eventually.of_forall (jet_initial hd hT k C x δ a n))
    (flow_cont hd hT hδ hξ n k _) hc hz hf

/-- Terminal moments at strictly positive comparison width. The same
limit holds for every deterministic cold word on every refining grid. -/
theorem jet_limit (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hg : March.Fine G) (hξ : ξ ∈ Ioo (0:ℝ) 1) (ha : Tendsto a atTop (𝓝 ξ))
    (k : Fin d) (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (n : ℕ) :
    Tendsto (fun m => jetMoment n k G C x δ a m (G m).size)
      atTop (𝓝 (solution n k x T δ ξ 1)) := by
  obtain ⟨hc,hz,hf⟩ := solution_spec hd hT hδ hξ n k x
  exact reach hd hT hδ hg hξ ha k C x n _ hc hz hf

#print axioms solution_spec
#print axioms reach
#print axioms jet_limit

end Recursion
end
end Landau.Sharp
