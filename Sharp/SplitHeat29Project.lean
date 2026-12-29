module
public import Sharp.SplitHeat29Adjust
public import Sharp.Drift28Project
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

theorem change_adjust (hd : 2 ≤ d) (hs : Standard μ) (t r : ℝ) (H : Space d) (i : Fin d) :
    changeRate (adjusted (prescribed μ t) r H) (clockTemp μ t) i =
      clockVarHalf μ t i - 2*meanSq μ t i + H i/r := by
  rw [← change_rate hd hs]
  unfold changeRate adjusted
  ring

def tilt (μ : Measure (Space d)) (k : Fin d) (t r : ℝ) (H : Space d) (κ : ℝ)
    (p : Space d) (i : Fin d) :=
  Delta.tilt μ k t r (H i) κ p i
def bias (μ : Measure (Space d)) (k : Fin d) (t r : ℝ) (H : Space d) (κ : ℝ)
    (p : Space d) (i : Fin d) :=
  Delta.bias μ k t r (H i) κ p i

theorem balance_projected (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (k : Fin d) (I p : Space d) (hp : ∀ i, 0 < p i) (hr : 0 < r) (H : Space d) (κ : ℝ) :
    balance (adjusted (prescribed μ t) r H) p (tilt μ k t r H κ p)
      (bias μ k t r H κ p) I (clockTemp μ t) (meanSq μ t) r -
      2*κ*Ray.response μ k t (tilt μ k t r H κ p) (bias μ k t r H κ p) =
    ∑ i, ((1/p i)*(I i-1/clockVar μ t i) + 2*Delta.α μ k t r (H i) κ i -
      p i*Delta.floor μ k t r (H i) κ i) := by
  unfold balance Ray.response
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : clockTemp μ t i = clockVar μ t i + meanSq μ t i := by
    unfold clockVar meanSq
    ring
  rw [change_adjust hd hs,he]
  exact Delta.project _ _ _ _ _ _ _ _ _ _ (hp i) (clockVar_pos hd hs ht i) hr
    _ _ _ _ rfl rfl rfl rfl

#print axioms balance_projected

end SplitHeat
end Dual
end
end Landau.Sharp
