module
public import Sharp.Observation29Test
public import Sharp.Observation29Average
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

def signedMean (k : Fin d) (x : Space d) (δ : ℝ) (g : Grid T) (F : Statistic d) :=
  𝔼 c, signed k x δ g c F

theorem prior_tilted (hd : 4 ≤ d) (hT : 0 < T)
    (k : Fin d) (x : Space d) (δ : ℝ) (G : ℕ → Grid T) (a : ℕ → ℝ)
    (j : ℕ) (p : Space d → ℝ) :
    prior (sequence k x δ G a j) (undo k x δ G a j) p =
      𝔼 c, tilted k x δ (a j) (G j) c p := by
  rw [prior_mean,Hinge.zip_average]
  exact Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun σ _ =>
    priorTerm_eq hd hT _ _ _ _ _ _ _ _

theorem prior_compare (hu : Strip d T δ v) (hg : March.Fine G)
    (ha : ∀ n, a n ∈ Ioc 0 (scale T)) (ht : Tendsto a atTop (𝓝 0))
    (k : Fin d) (x : Space d) (hf : Represents F p) :
    Tendsto (fun n => prior (sequence k x δ G a n) (undo k x δ G a n) p -
      signedMean k x δ (G n) F) atTop (𝓝 0) := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  have hl := average_zero (F:=fun n c =>
    tilted k x δ (a n) (G n) c p - signed k x δ (G n) c F)
    (fun C => tilt_limit hu hg ha ht k x C hf)
  simpa only [prior_tilted hu.dim hu.time,Finset.expect_sub_distrib,signedMean] using hl

theorem mismatch_eq (k : Fin d) (x : Space d) (δ : ℝ) (G : ℕ → Grid T)
    (a : ℕ → ℝ) (j : ℕ) (p q : Space d → ℝ) :
    mismatch (sequence k x δ G a j) (undo k x δ G a j) p q =
      𝔼 c, base k x δ (a j) (G j) c (fun y => (p (turn k (G j) c *ᵥ y) - q y)^2) := by
  rw [mismatch_mean,Hinge.zip_average]
  exact Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun σ _ =>
    mismatchTerm_eq _ _ _ _ _ _ _ _ _

#print axioms prior_compare
#print axioms mismatch_eq

end Observation
end
end Landau.Sharp
