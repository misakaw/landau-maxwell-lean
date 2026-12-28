module
public import Sharp.PeakMass28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable {x : Point m d}

theorem projected_diagonal (hx : Valid x) (w : Space d) :
    ∑ k, (vdot w (x.2 k))^2 = ∑ i, temp x i * (w i)^2 := by
  have hv (v : Space d) : (vdot w v)^2 = ∑ i, ∑ j, w i * w j * (v i * v j) := by
    rw [vdot,sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · unfold temp cov
    ring
  · intro j _ hji
    change w i * w j * cov x i j = _
    rw [hx.diagonal _ _ (Ne.symm hji),mul_zero]
  · simp

/-- Direction-by-direction description of all the energy lost in a
weak limit. The right hand side uses the full prescribed temperature. -/
theorem projected_split (hx : Valid x) (w : Space d) :
    (∫ v, (vdot w v)^2 ∂origin x) +
      (∑ k, if x.1 k = 0 then (vdot w (x.2 k))^2 else 0) =
        ∑ i, temp x i * (w i)^2 := by
  rw [origin,integral_atomic hx.nonneg,← Finset.sum_add_distrib,← projected_diagonal hx]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hv : vdot w (label x k) = (Real.sqrt (x.1 k))⁻¹ * vdot w (x.2 k) := by
    simp only [vdot,label,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hv]
  rcases (hx.nonneg k).eq_or_lt with h|h
  · simp [← h]
  · simp only [h.ne',↓reduceIte,add_zero,mul_pow,inv_pow,Real.sq_sqrt h.le]
    field_simp

theorem projected_le (hx : Valid x) (w : Space d) :
    (∫ v, (vdot w v)^2 ∂origin x) ≤ ∑ i, temp x i * (w i)^2 := by
  rw [← projected_split hx]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by split <;> positivity)

#print axioms projected_split

end Peak

end
end Landau.Sharp
