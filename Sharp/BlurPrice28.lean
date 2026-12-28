module
public import Sharp.BlurEdge28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}

variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {ξ : Curve 2}


theorem price (E : Experiment 2) (ht : 0 < t) (ht' : t ≤ 1/2)
    (H : Interpolation (Moving.frame j) A.start a δ) (hj : δ = diffusivity A.start j)
    (hn : MomentFlow ξ) (he : ξ 0 = A.start) (hu : u = Real.exp (-2*t))
    (hv : deriv (Shift.cloudEnergy A j t) 1 ≤
      (1/2)*(δ*scale t*tagInfo A (tagLogKernel A 0 t) j))
    (B : Space 2) :
    dissipationAt ξ t ≤ (∑ i, cost H t j i (heat u) (B i) (tagInfo A (tagLogKernel A 0 t) i)) +
      (1/2)*δ*u*tagInfo A (tagLogKernel A 0 t) j := by
  have hδ : 0 ≤ δ := hj.symm ▸ H.input.diffusivity_nonneg le_rfl j
  rcases hδ.eq_or_lt with h|h
  · subst h
    simp only [mul_zero,zero_mul,add_zero]
    exact endpoint_price E ht H hj hn he _ _
  have hp : 0 < u := by rw [hu]; positivity
  have hs := (scale_range ht).1
  have ha : heat u = u / scale t := by rw [heat,hu,scale]
  refine (H.estimate E h ht ht' hn he j (heat u) B).trans (add_le_add_right ?_ _)
  rw [ha]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ u/scale t)).trans_eq ?_
  field_simp

#print axioms price

end Blur.Plane

end
end Landau.Sharp
