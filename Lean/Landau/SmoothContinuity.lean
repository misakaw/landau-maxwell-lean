module

public import Landau.MeanCollision

@[expose] public section

/-! Continuity in time up to zero, and joint continuity after smoothing. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {μ : Measure (Space d)} {f : Space d → ℝ} {C : ℝ}
  (n : ℕ) (x z : Space d) (r : ℝ)

structure NormalizedWeak (μ : Curve d) : Prop extends Weak μ where
  normal : ∀ t, 0 ≤ t → Standard (μ t)

theorem one_sub_cut : ‖1 - cut n x‖ ≤ scale n * r2 x := by
  have hp : 0 ≤ scale n * r2 x := mul_nonneg (scale_pos n).le (r2_nonneg _)
  by_cases h : scale n * r2 x ≤ 1
  · have hb : scale n * r2 x ∈ Metric.closedBall 0 bump.rIn := by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hp]
      exact h
    rw [cut,bump.one_of_mem_closedBall hb,sub_self,norm_zero]
    exact hp
  · unfold cut
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr bump.le_one)]
    exact (sub_le_self _ bump.nonneg).trans (not_le.mp h).le

theorem bounded_integrable (μ : Measure (Space d)) [IsFiniteMeasure μ] (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hb)

theorem Standard.pairing_cut (hm : Standard μ) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) :
    dist (pairing μ f) (pairing μ (fun x => cut n x * f x)) ≤ scale n * C * d := by
  let _ := hm.prob
  have hi := bounded_integrable μ hf hb
  have hj := bounded_integrable (f := fun x => cut n x*f x) (C := C) μ ((smooth_cut n).continuous.mul hf)
    (fun x => by
      rw [norm_mul,Real.norm_eq_abs (cut n x),abs_of_nonneg (show 0 ≤ cut n x from bump.nonneg)]
      exact (mul_le_of_le_one_left (norm_nonneg _) bump.le_one).trans (hb x))
  have hg := hm.total.scale (scale n*C)
  dsimp only [pairing]
  rw [dist_eq_norm,← integral_sub hi hj,← hg.value]
  apply norm_integral_le_of_norm_le hg.integrable
  refine ae_of_all _ fun x => ?_
  rw [show f x-cut n x*f x = (1-cut n x)*f x by ring,norm_mul]
  calc
    _ ≤ (scale n * r2 x) * C :=
      mul_le_mul (one_sub_cut n x) (hb x) (norm_nonneg _)
        (mul_nonneg (scale_pos n).le (r2_nonneg x))
    _ = _ := by ring

theorem GaussTerm.average_diff (h : GaussTerm f) (hC : ∀ y, ‖fderiv ℝ f y‖ ≤ C)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    dist (average μ r f x) (average μ r f z) ≤ C * dist x z := by
  unfold average
  rw [dist_eq_norm,← integral_sub (h.affine_integrable μ x r) (h.affine_integrable μ z r)]
  have hb (y : Space d) : ‖f (x-r • y) - f (z-r • y)‖ ≤ C * dist x z := by
    have he := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun v _ => h.smooth.differentiable (by simp) v)
      (fun v _ => hC v) (convex_univ : Convex ℝ (Set.univ : Set (Space d)))
      (mem_univ (z-r • y)) (mem_univ (x-r • y))
    simpa only [sub_sub_sub_cancel_right,dist_eq_norm] using he
  exact (norm_integral_le_of_norm_le (integrable_const (C*dist x z))
    (ae_of_all μ hb)).trans (by simp)

namespace NormalizedWeak
variable {ν : Curve d} (h : NormalizedWeak ν)
include h

theorem cut_uniform (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) :
    TendstoUniformlyOn (fun n t => pairing (ν t) (fun x => cut n x*f x))
      (fun t => pairing (ν t) f) atTop (Ici 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun n => scale n * C * (d:ℝ)) atTop (𝓝 0) := by
    simpa using (scale_tendsto.mul_const C).mul_const (d:ℝ)
  exact (ht.eventually (gt_mem_nhds hε)).mono fun n hn t ht =>
    ((h.normal t ht).pairing_cut n hf hb).trans_lt hn

theorem bounded_continuous (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) :
    ContinuousOn (fun t => pairing (ν t) f) (Ici 0) :=
  (h.cut_uniform hf hb).continuousOn (Eventually.of_forall fun n =>
    h.cont _ ((smooth_cut n).continuous.mul hf) (cut_compact n).mul_right).frequently

theorem continuous_average (hf : GaussTerm f) :
    ContinuousOn (fun p : Phase d => average (ν p.1) r f p.2) (Ici 0 ×ˢ univ) := by
  obtain ⟨C,_,hC⟩ := hf.fderiv_bound
  obtain ⟨B,_,hB⟩ := hf.bounded
  intro p hp
  have hc : Continuous (fun y => f (p.2-r • y)) := hf.smooth.continuous.comp
    (show Continuous (fun y => p.2-r • y) by fun_prop)
  have hu := h.bounded_continuous (C := B) hc (fun y => hB _)
  have h₁ : ContinuousWithinAt (fun z : Phase d => average (ν z.1) r f p.2)
      (Ici 0 ×ˢ univ) p :=
    hu.comp (continuous_fst.continuousOn (s := Ici 0 ×ˢ (univ : Set (Space d))))
      (fun _ hz => hz.1) p hp
  have h₂ : Tendsto (fun z : Phase d => C*dist p.2 z.2) (𝓝[Ici 0 ×ˢ univ] p) (𝓝 0) := by
    have hh : Continuous (fun z : Phase d => C*dist p.2 z.2) := by fun_prop
    simpa using hh.continuousWithinAt (s := Ici 0 ×ˢ (univ : Set (Space d))) (x := p) |>.tendsto
  apply h₁.tendsto.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₂
  filter_upwards [self_mem_nhdsWithin] with z hz
  let _ := (h.normal z.1 hz.1).prob
  exact hf.average_diff p.2 z.2 r hC _

end NormalizedWeak
end
end Landau.Velocity
