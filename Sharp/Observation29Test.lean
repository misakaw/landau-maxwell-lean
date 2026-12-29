module
public import Sharp.Observation29Visible
public import Sharp.Moment29Paths
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Observation
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Recursion (Index State mean cov)
open March (Readout)
open Seed (Wick)
open Flex (Mat)
open scoped Matrix BigOperators
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y x : Space d} {i j k : Fin d}
variable {z : Space d}
open Dual.SplitHeat Landau.Velocity.Walk
open March (Grid)
open Branch (Word)
open Roll (Sign Pair Draw)
open Hinge (course course_fixed zip position covariance)
open Recursion (marked model)
open Keel (skeleton)
open Vista (Strip)
variable {T δ ξ v : ℝ} {g : Grid T} {c : Word g.size (Pair d)}
    {σ : Word g.size (Sign d)} {G : ℕ → Grid T} {a : ℕ → ℝ}
open Vane (packet sequence)
open Beryl (orientation undo)
open Pearl (prior mismatch)
variable {p q : Space d → ℝ}
open Moment (Represents Statistic)
variable {F : Statistic d} {C : ∀ n, Word (G n).size (Pair d)}

def base (k : Fin d) (x : Space d) (δ ξ : ℝ) (g : Grid T)
    (c : Word g.size (Pair d)) (p : Space d → ℝ) :=
  𝔼 σ, (hidden k x g δ ξ c σ).eval p

def tilted (k : Fin d) (x : Space d) (δ ξ : ℝ) (g : Grid T)
    (c : Word g.size (Pair d)) (p : Space d → ℝ) :=
  𝔼 σ, Hinge.signal k x g c σ g.size * (hidden k x g δ ξ c σ).eval p

def simple (k : Fin d) (x : Space d) (δ : ℝ) (g : Grid T)
    (c : Word g.size (Pair d)) (F : Statistic d) :=
  𝔼 σ, let X := model k g c x δ σ g.size
       F (mean X) (cov X)

def signed (k : Fin d) (x : Space d) (δ : ℝ) (g : Grid T)
    (c : Word g.size (Pair d)) (F : Statistic d) :=
  𝔼 σ, let X := model k g c x δ σ g.size
       X .signal * F (mean X) (cov X)

theorem value (hu : Strip d T δ v) (hξ : ξ ∈ Ioc (0:ℝ) (scale T))
    (k : Fin d) (x : Space d) (g : Grid T)
    (c : Word g.size (Pair d)) (σ : Word g.size (Sign d)) (hf : Represents F p) :
    (hidden k x g δ ξ c σ).eval p =
      F (mean (marked k g c x δ ξ σ g.size)) (cov (marked k g c x δ ξ σ g.size)) :=
  (hf.value (hidden_wick hu hξ k x g c σ)).symm

variable (hu : Strip d T δ v) (hg : March.Fine G)
  (ha : ∀ n, a n ∈ Ioc 0 (scale T)) (ht : Tendsto a atTop (𝓝 0))
include hu hg ha ht

theorem ordinary (k : Fin d) (x : Space d) (C : ∀ n, Word (G n).size (Pair d))
    (hf : Represents F p) :
    Tendsto (fun n => base k x δ (a n) (G n) (C n) p -
      simple k x δ (G n) (C n) F) atTop (𝓝 0) := by
  simp only [base,value hu (ha _) _ _ _ _ _ hf]
  exact hf.regular.endpoint hu.dim hu.time (Ioc_subset_Icc_self hu.range) hg ht k C x

theorem tilt_limit (k : Fin d) (x : Space d) (C : ∀ n, Word (G n).size (Pair d))
    (hf : Represents F p) :
    Tendsto (fun n => tilted k x δ (a n) (G n) (C n) p -
      signed k x δ (G n) (C n) F) atTop (𝓝 0) := by
  simp only [tilted,value hu (ha _) _ _ _ _ _ hf]
  exact hf.signed.endpoint hu.dim hu.time (Ioc_subset_Icc_self hu.range) hg ht k C x

#print axioms ordinary
#print axioms tilt_limit

end Observation
end
end Landau.Sharp
