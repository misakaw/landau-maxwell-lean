module
public import Sharp.TagTranslate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {M : ℝ → Fin d → ℝ} {φ : Space d → ℝ}

/-- Convolution with a time-dependent Gaussian preserves narrow continuity
even where the variance vanishes. -/
theorem tag_gauss_cont (h : LinearLaw M ν) {c : ℝ → ℝ} (hc : Continuous c)
    (f : BoundedContinuousFunction (Space d) ℝ) (hf : HasCompactSupport ⇑f) :
    ContinuousOn (fun t => ∫ z, pushTest f 1 (c t) z ∂(ν t).prod volume) (Ici 0) := by
  let F (s : ℝ) (z : Space d) := ∫ x, pushTest f 1 (c s) (x,z) ∂ν s
  suffices ContinuousOn (fun t => ∫ z, F t z) (Ici 0) by
    apply this.congr
    intro t ht
    have := h.prob t ht
    exact integral_prod_symm _ (pushTest_integrable f 1 (c t))
  intro t ht
  apply tendsto_integral_filter_of_dominated_convergence (F := F)
    (fun z => gauss 1 z * ‖f‖) _ _
    ((mean_gauss d zero_lt_one).integrable.mul_const ‖f‖)
  · refine ae_of_all _ fun z => ?_
    have ht' := tag_translated h f.continuous hf
      (w := fun s => Real.sqrt (c s) • z) (by fun_prop) t ht
    simpa only [F,pushTest,one_smul,integral_const_mul] using!
      ht'.tendsto.const_mul (gauss 1 z)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have := h.prob s hs
    exact (pushTest_integrable (μ := ν s) f 1 (c s)).integral_prod_right.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have := h.prob s hs
    refine ae_of_all _ fun z => ?_
    unfold F
    refine le_trans (norm_integral_le_of_norm_le
      (integrable_const (gauss 1 z * ‖f‖)) ?_) (by simp)
    refine ae_of_all _ fun x => ?_
    unfold pushTest
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (gauss_pos _ zero_lt_one)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (gauss_pos _ zero_lt_one).le

#print axioms tag_gauss_cont

end
end Landau.Sharp
