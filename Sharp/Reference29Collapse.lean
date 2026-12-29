module
public import Sharp.Reference29Shadow
public import Sharp.Orientation29Mean
public import Sharp.Observation29Prior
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

def multiplier (d : ℕ) (g : Grid T) (i : ℕ) :=
  Hinge.gain d T (node d g i) 0 * factor d g (i+1)

def averaged (g : Grid T) (x : Space d) (i : ℕ) := multiplier d g i • x

theorem average_injection (hd : 2 ≤ d) (k : Fin d) (x : Space d) (g : Grid T)
    (σ : Word g.size (Sign d)) (hi : n < g.size) :
    (𝔼 c, injection k g (tilt k g c x) σ n) =
      injection k g (averaged g x) σ n := by
  have hz : Roll.unit k (σ ⟨n,hi⟩) k = 0 := by simp [Roll.unit]
  simp only [cold_injection _ _ _ _ _ hi,← Finset.mul_expect]
  change root d g n * Hinge.gain d T (node d g n) 0 *
      (𝔼 c, atStep k g (Roll.unit k (σ ⟨n,hi⟩)) (n+1) c ⬝ᵥ x) = _
  rw [Orientation.mean_projection hd hz x (show n+1 ≤ g.size from hi),
    injection,dite_eq_left hi,averaged,multiplier,dotProduct_smul,smul_eq_mul]
  ring

theorem average_signal (hd : 2 ≤ d) (k : Fin d) (x : Space d) (g : Grid T)
    (σ : Word g.size (Sign d)) :
    (𝔼 c, signal k g (tilt k g c x) σ g.size) =
      signal k g (averaged g x) σ g.size := by
  unfold signal
  rw [Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun _ hi => average_injection hd _ _ _ _ (Finset.mem_range.mp hi)

def plain (k : Fin d) (x : Space d) (δ : ℝ) (g : Grid T) (F : Statistic d) :=
  𝔼 σ, let X := path k x δ g σ g.size
       F X.1 X.2

def biased (k : Fin d) (x : Space d) (δ : ℝ) (g : Grid T) (w : ℕ → Space d)
    (F : Statistic d) :=
  𝔼 σ, let X := path k x δ g σ g.size
       signal k g w σ g.size * F X.1 X.2

theorem simple_eq (k : Fin d) (x : Space d) (δ : ℝ) (g : Grid T)
    (c : Word g.size (Pair d)) (F : Statistic d) :
    Observation.simple k x δ g c F = plain k x δ g F := by
  unfold Observation.simple plain
  refine Finset.expect_congr rfl fun σ _ => ?_
  rw [model_eq]
  rfl

theorem signed_eq (hd : 2 ≤ d) (k : Fin d) (x : Space d) (δ : ℝ) (g : Grid T)
    (F : Statistic d) :
    signedMean k x δ g F = biased k x δ g (averaged g x) F := by
  unfold signedMean Observation.signed biased
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun σ _ => ?_
  have he (c : Word g.size (Pair d)) := model_eq k g c x δ σ
  simp only [he]
  change (𝔼 c, signal k g (tilt k g c x) σ g.size *
      F (path k x δ g σ g.size).1 (path k x δ g σ g.size).2) = _
  rw [← Finset.expect_mul,average_signal hd]

#print axioms average_signal
#print axioms simple_eq
#print axioms signed_eq

end Reference
end
end Landau.Sharp
