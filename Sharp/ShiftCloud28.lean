module
public import Sharp.ShiftDilation28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {ι : Type*} [Fintype ι] {j : Fin d} {ε : ℝ}

theorem cloud_side (hd : 2 ≤ d) (A : Cloud ι d) (hs : Standard A.start) (j : Fin d) :
    ∑ i, A.p i * r2 (off j (A.z i)) = order d * diffusivity A.start j := by
  have h : ∑ i, A.p i * r2 (A.z i) = (d:ℝ) :=
    (A.integral_start _).symm.trans hs.total.value
  simp only [off_sq,mul_sub,Finset.sum_sub_distrib,h,← A.diagonal_start,diffusivity]
  rw [mul_div_cancel₀ _ (order_pos hd).ne']

variable [NeZero d]

def cloudEnergy (A : Cloud ι d) (j : Fin d) (t s : ℝ) :=
  ∑ i, A.p i * dilation A.start j t (A.z i) s

theorem cloudEnergy_one (A : Cloud ι d) (j : Fin d) (t : ℝ) :
    cloudEnergy A j t 1 = ∑ i, A.p i * entropyAt (tagLaw A.start (A.z i) 1) t := by
  simp only [cloudEnergy,dilation_one]

theorem Rays.cloud_bound {A : Cloud ι d} (hr : Rays A.start j t ε)
    (hd : 2 ≤ d) (hA : Standard A.start) (ht : 0 < t) (hs : 0 ≤ s) :
    DifferentiableAt ℝ (cloudEnergy A j t) s ∧
      deriv (cloudEnergy A j t) s ≤ ε*s*(order d * (diffusivity A.start j/t)) := by
  have h (i : ι) := hr.dilation_bound ht (A.z i) hs
  have hc := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (h i).1.hasDerivAt.const_mul (A.p i))
  refine ⟨hc.differentiableAt,?_⟩
  unfold cloudEnergy
  rw [hc.deriv,← mul_div_assoc,← cloud_side hd A hA j,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (h i).2 (A.positive i).le).trans_eq (by ring)

#print axioms cloud_side
#print axioms Rays.cloud_bound

end Shift

end
end Landau.Sharp
