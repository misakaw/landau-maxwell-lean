module
public import Sharp.ClockTangent
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {φ : Space d → ℝ}

theorem clock_hessian_bound (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ (x v : Space d) (r : ℝ), |secondArc φ x 0 v r| ≤ C * r2 v := by
  have hk (i j : Fin d) : HasCompactSupport (D j (D i φ)) :=
    (hc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e j)
  choose B hB using fun i j =>
    (hk i j).exists_bound_of_continuous (smooth_D j (smooth_D i hφ)).continuous
  refine ⟨∑ i, ∑ j, B i j, fun x v r => ?_⟩
  simp only [secondArc,tangent,smul_zero,zero_add,Pi.zero_apply,mul_zero,zero_mul,
    Walk.along,Finset.mul_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hv : |v i*v j| ≤ r2 v := by
    apply abs_le.mpr
    constructor <;> linarith only [coord_sq v i,coord_sq v j,sq_nonneg (v i-v j),
      sq_nonneg (v i+v j)]
  rw [← mul_assoc,abs_mul,mul_comm (B i j)]
  exact mul_le_mul hv (by simpa only [Real.norm_eq_abs] using hB i j (arc x 0 v r))
    (abs_nonneg _) (r2_nonneg _)

theorem clock_taylor (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ (x v : Space d) (h : ℝ), 0 < h →
      |φ (x+h • v) - φ x - h*(∑ i, D i φ x*v i)| ≤ h^2*C*r2 v := by
  obtain ⟨C,hC⟩ := clock_hessian_bound hφ hc
  refine ⟨C/2,fun x v h hh => ?_⟩
  obtain ⟨u,_,he⟩ := even_taylor
    (f := fun r => φ (arc x 0 v r) - r * slopeArc φ x 0 v 0)
    (g := fun r => slopeArc φ x 0 v r - slopeArc φ x 0 v 0)
    (h := fun r => secondArc φ x 0 v r)
    (fun r => ((along_deriv x 0 v hφ r).sub
      ((hasDerivAt_id' r).mul_const (slopeArc φ x 0 v 0))).congr_deriv (by rw [one_mul]))
    (fun r => (second_deriv x 0 v hφ r).sub_const _) (sub_self _) hh
  have hs : slopeArc φ x 0 v 0 = ∑ i, D i φ x*v i := by
    simp only [slopeArc,tangent,smul_zero,zero_add,arc,zero_smul,add_zero,Walk.along]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hs,show arc x 0 v h = x+h • v by simp [arc],show arc x 0 v 0 = x by simp [arc],
    zero_mul,sub_zero,sub_right_comm] at he
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hC x v u)
    (show (0:ℝ) ≤ 2 by norm_num)) (sq_nonneg h)).trans_eq (by ring)

#print axioms clock_taylor

end
end Landau.Sharp
