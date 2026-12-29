module
public import Sharp.Reference29Cancellation
public import Sharp.Reference29Exchange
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
open Moment (Statistic Represents)
open Landau.Sharp.Orientation (factor atStep)
open Observation (signedMean base)
variable {F : Statistic d} {p : Space d → ℝ} {G : ℕ → Grid T}
    {v : ℝ} {a : ℕ → ℝ} {c : Word g.size (Pair d)}
open Landau.Sharp.Orientation (damping)
open Hinge (gain)
open Vista (rho clock)
variable {φ I : ℕ → ℕ}
open Vane (sequence)
open Beryl (undo)

theorem moving_weights (hd : 4 ≤ d) (hT : 0 < T) (hg : March.Fine G) (x : Space d) :
    Approaches G (fun m => averaged (G m) x) (coefficient d T • x) := by
  intro φ hφ I hi r hr ht
  exact (multiplier_limit hd hT hg hφ hi hr ht).smul tendsto_const_nhds

theorem biased_state (k : Fin d) (g : Grid T) (x : Space d) (δ : ℝ)
    (w : ℕ → Space d) (F : Statistic d) :
    (𝔼 σ, let X := shadow k g x δ w σ g.size
          X .signal * F (mean X) (cov X)) = biased k x δ g w F := by
  refine Finset.expect_congr rfl fun σ _ => ?_
  rw [shadow_eq _ _ _ _ _ _ le_rfl]
  rfl

theorem biased_limit (hd : 4 ≤ d) (hT : 0 < T) (hg : March.Fine G)
    (k : Fin d) (x : Space d) (δ : ℝ) (hf : Represents F p) :
    Tendsto (fun m => signedMean k x δ (G m) F -
        biased k x δ (G m) (fun _ => coefficient d T • x) F) atTop (𝓝 0) := by
  have ht := (moving_weights hd hT hg x).exchange hd hT hg k x δ hf.signed
  simp only [signed_eq (show 2 ≤ d by omega),← biased_state]
  exact ht

theorem ordinary (hu : Vista.Strip d T δ v) (hg : March.Fine G)
    (ha : ∀ n, a n ∈ Ioc 0 (scale T)) (ht : Tendsto a atTop (𝓝 0))
    (k : Fin d) (x : Space d) (C : ∀ n, Word (G n).size (Pair d))
    (hf : Represents F p) :
    Tendsto (fun m => base k x δ (a m) (G m) (C m) p - plain k x δ (G m) F)
      atTop (𝓝 0) := by
  simpa only [simple_eq] using Observation.ordinary hu hg ha ht k x C hf

theorem tilted (hu : Vista.Strip d T δ v) (hg : March.Fine G)
    (ha : ∀ n, a n ∈ Ioc 0 (scale T)) (ht : Tendsto a atTop (𝓝 0))
    (k : Fin d) (x : Space d) (hf : Represents F p) :
    Tendsto (fun m => Pearl.prior (sequence k x δ G a m) (undo k x δ G a m) p -
      biased k x δ (G m) (fun _ => coefficient d T • x) F) atTop (𝓝 0) := by
  have hs := Observation.prior_compare hu hg ha ht k x hf
  have hb := biased_limit hu.dim hu.time hg k x δ hf
  simpa only [sub_add_sub_cancel,zero_add] using hs.add hb

#print axioms moving_weights
#print axioms ordinary
#print axioms tilted

end Reference
end
end Landau.Sharp
