module
public import Sharp.SplitHeat29OrbitBound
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

variable {ι : Type*} [Fintype ι]

theorem pool_scatter (B : Cloud ι d) (k : Fin d) (M p : Space d) (u : ℝ)
    (U : ι → Scalar d) :
    (∑ l, B.p l * scatter k M p (info (U l)) u) = scatter k M p (tagInfo B U) u := by
  unfold scatter tagInfo
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem scatter_mono {p I J : Space d} (hd : 2 ≤ d) (hp : ∀ i, 0 < p i)
    (hi : ∀ i, i ≠ k → I i ≤ J i) (M : Space d) (u : ℝ) :
    scatter k M p I u ≤ scatter k M p J u := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) (one_div_pos.mpr (order_pos hd)).le
  by_cases h : missing k i j = 0
  · simp only [h,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi i (indices h).1)
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hp j).le)) (missing_nonneg _ _ _)

#print axioms pool_scatter
#print axioms scatter_mono

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
