module
public import Sharp.Moment29Rule
public import Sharp.Moment29Regular
public import Sharp.Recursion29Reach
public import Sharp.Recursion29Compare
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Moment
variable {d : ℕ}

open Recursion (Index State jet marked model)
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
    {B₁ : Read (Index d)} {F₁ : Test (Index d)} {n : ℕ}

def lastJet (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) (x : Space d)
    (δ ξ : ℝ) (σ : Word g.size (Sign d)) :=
  jet k g c x δ ξ σ g.size

def terminal (k : Fin d) (x : Space d) (T δ ξ : ℝ) : Series (Index d) :=
  fun n => Recursion.solution n k x T δ ξ 1

def deviation (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) (x : Space d)
    (δ ξ : ℝ) : Integral (Index d) :=
  fun f => (𝔼 σ, f (marked k g c x δ ξ σ g.size)) -
    𝔼 σ, f (model k g c x δ σ g.size)

theorem deviation_linear (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (x : Space d) (δ ξ : ℝ) : Recursion.Linear (deviation k g c x δ ξ) :=
  (prior_linear (fun σ => marked k g c x δ ξ σ g.size)).minus
    (prior_linear (fun σ => model k g c x δ σ g.size))

theorem ordinary (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hg : March.Fine G) (hξ : ξ ∈ Ioo (0:ℝ) 1) (ha : Tendsto a atTop (𝓝 ξ))
    (k : Fin d) (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) :
    Tracks (fun m => prior (lastJet k (G m) (C m) x δ (a m))) (terminal k x T δ ξ) :=
  fun n s => tendsto_pi_nhds.mp (Recursion.jet_limit hd hT hδ hg hξ ha k C x n) s

theorem endpoint (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hg : March.Fine G) (ha : Tendsto a atTop (𝓝 0))
    (k : Fin d) (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) :
    Tracks (fun m => deviation k (G m) (C m) x δ (a m)) 0 :=
  fun _ s => Recursion.compare_monomial hd hT hδ hg ha k C x s

theorem Computes.ordinary (hf : Computes ξ F₁ B₁) (hd : 4 ≤ d) (hT : 0 < T)
    (hδ : δ ∈ Icc (0:ℝ) (scale T)) (hg : March.Fine G)
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (ha : Tendsto a atTop (𝓝 ξ))
    (k : Fin d) (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) :
    Tendsto (fun m => 𝔼 σ, F₁ (a m) (lastJet k (G m) (C m) x δ (a m) σ))
      atTop (𝓝 (B₁ (terminal k x T δ ξ))) :=
  hf.limit (fun m => prior_linear (lastJet k (G m) (C m) x δ (a m)))
    (Moment.ordinary hd hT hδ hg hξ ha k C x) ha

theorem Regular.endpoint (hf : Regular 0 F₁) (hd : 4 ≤ d) (hT : 0 < T)
    (hδ : δ ∈ Icc (0:ℝ) (scale T)) (hg : March.Fine G)
    (ha : Tendsto a atTop (𝓝 0)) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) :
    Tendsto (fun m => deviation k (G m) (C m) x δ (a m) (F₁ (a m))) atTop (𝓝 0) :=
  hf.diff (fun m => deviation_linear k (G m) (C m) x δ (a m))
    (Moment.endpoint hd hT hδ hg ha k C x) ha

#print axioms Computes.ordinary
#print axioms Regular.endpoint

end Moment
end
end Landau.Sharp
