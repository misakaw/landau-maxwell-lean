module
public import Sharp.SplitHeat29OrbitOffset
public import Sharp.SplitHeat29OrbitToll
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

variable {u : Scalar d} {m₀ : Space d}

theorem side_adjusted_pair (ht : Tails (law u)) (hu : TagFields u)
    (i j : Fin d) (q b m : Space d) :
    sidePair u (Dual.adjusted u q b m) i j =
      sidePair u (offset q (fun l => b l*m l)) i j + (∫ x, (rot i j u x)^2 ∂law u) := by
  let f := offset q (fun l => b l*m l)
  have hf := offset_poly q (fun l => b l*m l)
  have hx : MemLp (rot i j u) 2 (law u) := hu.field (.inr (i,j))
  have hc : Integrable (fun x => rot i j f x*(-rot i j u x)) (law u) :=
    (ht.lp (hf.spin i j)).integrable_mul hx.neg
  have he : Integrable (fun x => (rot i j u x)^2) (law u) := by
    simp only [sq]
    exact hx.integrable_mul hx
  unfold sidePair
  rw [← integral_add hc he]
  apply integral_congr_ae
  filter_upwards with x
  change rot i j (fun y => f y-u y) x * (-rot i j u x) =
    rot i j f x * (-rot i j u x) + (rot i j u x)^2
  unfold rot
  rw [D_sub j x hf.smooth hu.smooth,D_sub i x hf.smooth hu.smooth]
  ring

theorem side_adjusted [IsProbabilityMeasure (law u)] (ht : Tails (law u)) (hu : TagFields u)
    (k : Fin d) (q b : Space d) (hm : ∀ i, firstMoment (law u) i = m₀ i) :
    sideForm k u (Dual.adjusted u q b m₀) =
      -2*toll k (Velocity.diagonal (law u)) (fun i => (m₀ i)^2) q b + spinInfo k u := by
  rw [← sum_toll,sideForm,spinInfo,← mul_add,← Finset.sum_add_distrib]
  refine congrArg ((1/order d)*·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : missing k i j = 0
  · simp only [hz,zero_mul,add_zero]
  rw [side_adjusted_pair ht hu,side_offset ht hu (indices hz).2.2 q b hm,mul_add]

#print axioms side_adjusted

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
