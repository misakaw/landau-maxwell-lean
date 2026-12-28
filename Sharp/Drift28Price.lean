module
public import Sharp.Drift28Project
public import Sharp.Drift28Raw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Delta

def allowance (μ : Measure (Space d)) (k : Fin d) (t r h κ : ℝ) (p P : Space d) :=
  ∑ i, p i * (P i + floor μ k t r h κ i)

def price (μ : Measure (Space d)) (k : Fin d) (t r h κ : ℝ) (p P U I : Space d) :=
  ∑ i, (2*α μ k t r 0 κ i + p i*P i + (1/p i-2*h+U i)*(I i-1/clockVar μ t i) +
    U i/clockVar μ t i)

theorem total_price (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (k : Fin d) (I P U p : Space d) (hp : ∀ i, 0 < p i) (hr : 0 < r) (h κ : ℝ) :
    allowance μ k t r h κ p P +
      balance (offset (prescribed μ t) r h) p (tilt μ k t r h κ p) (bias μ k t r h κ p)
        I (clockTemp μ t) (meanSq μ t) r -
      2*κ*Ray.response μ k t (tilt μ k t r h κ p) (bias μ k t r h κ p) +
      (∑ i, U i * I i) - 2*h * (∑ i, I i) = price μ k t r h κ p P U I := by
  rw [add_sub_assoc (allowance μ k t r h κ p P),balance_projected hd hs ht k _ _ hp hr]
  unfold price allowance
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold α
  ring

theorem price_mono (μ : Measure (Space d)) (k : Fin d) (t r h κ : ℝ) (p P U : Space d)
    (hw : ∀ i, 0 ≤ 1/p i - 2*h + U i) {I I' : Space d} (hi : ∀ i, I i ≤ I' i) :
    price μ k t r h κ p P U I ≤ price μ k t r h κ p P U I' := by
  refine Finset.sum_le_sum fun i _ => add_le_add (add_le_add le_rfl ?_) le_rfl
  exact mul_le_mul_of_nonneg_left (sub_le_sub (hi i) le_rfl) (hw i)

#print axioms total_price
#print axioms price_mono

end Delta

end Dual

end
end Landau.Sharp
