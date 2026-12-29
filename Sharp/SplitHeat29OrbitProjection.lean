module
public import Sharp.SplitHeat29OrbitScalar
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

namespace Orbit

def tilt (μ : Measure (Space d)) (k : Fin d) (t r : ℝ) (H : Space d) (κ : ℝ)
    (p : Space d) (i : Fin d) :=
  p i*α μ k t r (H i) κ i-1/clockVar μ t i
def bias (μ : Measure (Space d)) (k : Fin d) (t r : ℝ) (H : Space d) (κ : ℝ)
    (p : Space d) (i : Fin d) :=
  -tilt μ k t r H κ p i+p i*β k r κ i

theorem balance_projected (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (k : Fin d) (I p : Space d) (hp : ∀ i, 0 < p i) (hr : 0 < r) (H : Space d) (κ : ℝ) :
    balance (adjusted (prescribed μ t) r H) p (tilt μ k t r H κ p)
      (bias μ k t r H κ p) I (clockTemp μ t) (meanSq μ t) r -
      2*κ*Ray.response μ k t (tilt μ k t r H κ p) (bias μ k t r H κ p) -
      2*r*toll k (clockTemp μ t) (meanSq μ t) (tilt μ k t r H κ p) (bias μ k t r H κ p) =
    ∑ i, ((1/p i)*(I i-1/clockVar μ t i) + 2*α μ k t r (H i) κ i -
      p i*floor μ k t r (H i) κ i) := by
  unfold balance Ray.response toll
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : clockTemp μ t i = clockVar μ t i + meanSq μ t i := by
    unfold clockVar meanSq
    ring
  rw [change_adjust hd hs,he]
  exact scalar _ _ _ _ _ _ _ _ _ _ _ _ (hp i) (clockVar_pos hd hs ht i) hr
    _ _ _ _ rfl rfl rfl rfl

#print axioms balance_projected

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
