module
public import Sharp.Recursion29Jet
public import Sharp.Recursion29Flow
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

def jetMoment (n : ℕ) (k : Fin d) (G : ℕ → Grid T)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (δ : ℝ) (a : ℕ → ℝ)
    (m i : ℕ) : Tensor d n :=
  moments n (jet k (G m) (C m) x δ (a m)) i

def dynamics (n : ℕ) (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d) (G : ℕ → Grid T)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (δ : ℝ) (a : ℕ → ℝ) :=
  Loom.operators n (fun m => Intrinsic.grid hd hT (G m)) (uniform (Sign d))
    (left k G C (hotAt δ T k x) (positive d G δ a))
    (right k G C (hotAt δ T k x) (positive d G δ a))

def atNode (n : ℕ) (k : Fin d) (G : ℕ → Grid T) (x : Space d) (δ ξ : ℝ)
    (m i : ℕ) :=
  flow n k (hotAt δ T k x) T δ ξ (node d (G m) i)

def starting (n : ℕ) (k : Fin d) (x : Space d) (T δ : ℝ) : Tensor d n :=
  atWord n (beginAt (coldAt δ T k x))

theorem jet_initial (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (δ : ℝ) (a : ℕ → ℝ) (n m : ℕ) :
    jetMoment n k G C x δ a m 0 = starting n k x T δ :=
  (jet_paths hd hT k C x δ a m).init n

theorem jet_evolves (hd : 4 ≤ d) (hT : 0 < T) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (δ : ℝ) (a : ℕ → ℝ) (n m : ℕ) :
    Loom.Evolves (Intrinsic.grid hd hT (G m)) (dynamics n hd hT k G C x δ a m)
      (jetMoment n k G C x δ a m) :=
  ((jet_paths hd hT k C x δ a m).propagation
    (fun _ _ => left_aligned _ _ _ _ _ _ _) n).evolves

theorem jet_paired (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hg : March.Fine G) (hξ : ξ ∈ Ioo (0:ℝ) 1) (ha : Tendsto a atTop (𝓝 ξ))
    (k : Fin d) (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (n : ℕ) :
    Loom.Paired (fun m => Intrinsic.grid hd hT (G m)) (dynamics n hd hT k G C x δ a)
      (atNode n k G x δ ξ) := by
  have h := positive_tends hd hT hδ hg hξ ha k C
  let b := hotAt δ T k x
  exact limiting n hd hT hg (h.front b) (h.back b) (fun _ _ _ _ => leading_linear _ _ _)
    (fun _ _ _ _ => trailing_stable (by omega) k b rfl)
    (flow_cont hd hT hδ hξ n k b) (fun _ _ _ _ => rfl)

#print axioms jet_evolves
#print axioms jet_paired

end Recursion
end
end Landau.Sharp
