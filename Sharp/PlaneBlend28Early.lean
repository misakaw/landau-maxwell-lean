module
public import Sharp.PlaneBlend28Labels
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBlend

open PlaneMix PlaneAxis PlaneBox PlaneHeat PlaneTilt
open Landau.Dynamics Landau.Velocity.Atom

variable {x y p : ℝ}


variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {j : Fin 2} {ε : ℝ}

/-- The shear at the parabolic boundary already has the correct sign.
The limiting constant is independent of the choice of the parent cloud. -/
theorem small_increment (hs : Standard A.start) (ht : 0 < t)
    (hy : y ∈ Ioo (0:ℝ) 1) (hj : scale t*y = diffusivity A.start j) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b ∈ Icc (0:ℝ) 1,
      energy A j t y r 1 - energy A j t y r b ≤ ε := by
  filter_upwards [Shift.uniform_rays (d:=2) le_rfl he,self_mem_nhdsWithin] with r hh hr b hb
  obtain ⟨hσ,hδ,hm⟩ := comparison_at hr hy j
  have hc := hh j _ hσ hm
  have hr' : 0 < r := hr
  calc
    _ ≤ ε/2*(1^2-b^2)*
        ((∑ k, A.p k*r2 (Shift.off j (label j t r (A.z k))))/r) := by
      rw [energy,energy,← Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hu := hc.finite hr (label j t r (A.z k)) hb.1 hb.2
      rw [point_identity hσ hδ] at hu
      rw [← mul_sub]
      exact (mul_le_mul_of_nonneg_left hu (A.positive k).le).trans_eq (by ring)
    _ ≤ ε := by
      rw [label_second hs ht hr hj]
      have ha := (scale_range hr').1
      have hp : scale r*y/r ≤ 2 := by
        rw [div_le_iff₀ hr']
        exact (mul_le_of_le_one_right ha.le hy.2.le).trans (Shift.scale_top r)
      have hz := div_nonneg (mul_nonneg ha.le hy.1.le) hr'.le
      have hu := mul_le_mul_of_nonneg_left (sub_le_self ((1:ℝ)^2) (sq_nonneg b))
        (show 0 ≤ ε/2 by positivity)
      exact (mul_le_mul hu hp hz (by positivity)).trans_eq (by ring)

/-- One-sided increments suffice, so no derivative at time zero
and no continuity of a mixed entropy derivative there is needed. -/
theorem left_derivative {F : ℝ → ℝ} {C : ℝ} (h : DifferentiableAt ℝ F 1)
    (hh : ∀ b ∈ Ico (0:ℝ) 1, F 1 - F b ≤ C*(1-b)) :
    deriv F 1 ≤ C := by
  have hm : (1:ℝ) ∉ Iio (1:ℝ) := by simp
  have ht := (hasDerivWithinAt_iff_tendsto_slope' hm).mp h.hasDerivAt.hasDerivWithinAt
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with b hb hb'
  rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr hb)]
  linarith only [hh b ⟨(show 0 < b from hb').le,hb⟩]

#print axioms small_increment
#print axioms left_derivative

end PlaneBlend

end
end Landau.Sharp
