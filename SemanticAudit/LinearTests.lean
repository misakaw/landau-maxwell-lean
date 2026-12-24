module

public import Landau.Paper

@[expose] public section

/-! Testing a prescribed linear equation against translated Gaussians.
Only the local second moment bound and the probability normalization are needed for the cutoff. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {ν : Curve d} {M : ℝ → Fin d → ℝ}
  {μ : Measure (Space d)} {φ : Space d → ℝ} {x : Space d} {r s t b C : ℝ}


theorem cut_error [IsProbabilityMeasure μ] (hm : SecondMoments μ)
    (n : ℕ) (hc : Continuous φ) (hb : ∀ y, ‖φ y‖ ≤ C) :
    dist (pairing μ φ) (pairing μ (fun y => cut n y * φ y)) ≤
      scale n * C * (∫ y, r2 y ∂μ) := by
  have hi := bounded_integrable μ hc hb
  have hj := bounded_integrable (f := fun y => cut n y * φ y) (C := C)
    μ ((smooth_cut n).continuous.mul hc) (fun y => by
      rw [norm_mul, Real.norm_eq_abs (cut n y), abs_of_nonneg (show 0 ≤ cut n y from bump.nonneg)]
      exact (mul_le_of_le_one_left (norm_nonneg _) bump.le_one).trans (hb y))
  unfold pairing
  rw [dist_eq_norm, ← integral_sub hi hj, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hm.total.integrable.const_mul _)
  refine ae_of_all _ fun y => ?_
  rw [show φ y - cut n y * φ y = (1 - cut n y) * φ y by ring, norm_mul]
  exact (mul_le_mul (one_sub_cut n y) (hb y) (norm_nonneg _)
    (mul_nonneg (scale_pos n).le (r2_nonneg y))).trans_eq (by ring)

theorem approx (h : LinearLaw M ν) (hc : Continuous φ) (hb : ∀ y, ‖φ y‖ ≤ C)
    (hT : 0 ≤ b) :
    TendstoUniformlyOn (fun n t => pairing (ν t) (fun y => cut n y * φ y))
      (fun t => pairing (ν t) φ) atTop (Icc 0 b) := by
  obtain ⟨L,hl⟩ := h.bounded _ hT
  have hC := (norm_nonneg _).trans (hb 0)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have ht : Tendsto (fun n => scale n * C * L) atTop (𝓝 0) := by
    simpa using (scale_tendsto.mul_const C).mul_const L
  refine (ht.eventually (gt_mem_nhds he)).mono fun n hn u hu => ?_
  let _ := h.prob u hu.1
  exact (cut_error (h.second _ hu.1) n hc hb).trans_lt
    ((mul_le_mul_of_nonneg_left (hl _ hu) (mul_nonneg (scale_pos n).le hC)).trans_lt hn)

theorem bounded_cont (h : LinearLaw M ν) (hc : Continuous φ) (hb : ∀ y, ‖φ y‖ ≤ C) :
    ContinuousOn (fun t => pairing (ν t) φ) (Ici 0) := by
  intro t ht
  have hu := approx h hc hb (le_trans (show 0 ≤ t from ht) (lt_add_one t).le)
  have hv := hu.continuousOn (Eventually.of_forall fun n =>
    (h.cont _ ((smooth_cut n).continuous.mul hc) (cut_compact n).mul_right).mono
      (show Icc 0 (t+1) ⊆ Ici (0:ℝ) from fun _ hu => hu.1)).frequently
  apply (hv t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)))

theorem translated_cont (h : LinearLaw M ν) (hf : Translated x r φ) :
    ContinuousOn (fun t => pairing (ν t) φ) (Ici 0) := by
  obtain ⟨_,_,hb⟩ := hf.bounded
  exact bounded_cont h hf.smooth.continuous hb

theorem rhs_cont (h : LinearLaw M ν) (hf : Translated x r φ)
    (hc : ∀ i, Continuous (fun u => M u i)) :
    ContinuousOn (fun t => pairing (ν t) (backward (M t) φ)) (Ioi 0) := by
  have h₀ := (translated_cont h (hf.backward_test 0)).mono Ioi_subset_Ici_self
  have h₁ (i : Fin d) := (hc i).continuousOn.mul
    ((translated_cont h ((hf.partialD i).partialD i)).mono Ioi_subset_Ici_self)
  refine ((continuousOn_finsetSum Finset.univ fun i _ => h₁ i).add h₀).congr ?_
  intro t ht
  let _ := h.prob t (le_of_lt ht)
  exact hf.pairing_decompose _ _

theorem derivative (h : LinearLaw M ν) (hf : Translated x r φ)
    (hc : ∀ i, Continuous (fun u => M u i)) (ha : ∀ u, 0 ≤ u → Allowed (M u))
    (ht : 0 < t) :
    HasDerivAt (fun u => pairing (ν u) φ) (pairing (ν t) (backward (M t) φ)) t := by
  obtain ⟨C,hC⟩ := hf.bound_clip
  have h₁ (n : ℕ) := h.cont _ (clip_smooth n hf.smooth).continuous (clip_compact n φ)
  have h₂ (n : ℕ) := h.equation _ (clip_smooth n hf.smooth) (clip_compact n φ)
  refine time_limit (C := C) h₁ (rhs_cont h hf hc) h₂ ?_ ?_ ?_ ht
  · intro n u hu
    let _ := h.prob u hu
    apply le_trans (norm_integral_le_of_norm_le (integrable_const C)
      (ae_of_all _ (hC _ (ha u hu) n)))
    simp
  · intro u hu
    obtain ⟨_,_,hb⟩ := hf.bounded
    exact (approx h hf.smooth.continuous hb hu).tendsto_at (right_mem_Icc.mpr hu)
  · intro u hu
    let _ := h.prob u hu
    exact hf.limit_backward_pair (ha _ hu)

theorem fixed_smoothing (h : LinearLaw M ν)
    (hc : ∀ i, Continuous (fun u => M u i)) (ha : ∀ u, 0 ≤ u → Allowed (M u))
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (x : Space d) :
    HasDerivAt (fun u => mix (ν u) r s x)
      (generator (weights (smoothedCoeff (M t) r s) (order d)) (mix (ν t) r s) x) t := by
  let _ := h.prob t ht.le
  have hf := derivative h (Translated.kernel_test x hr hs) hc ha ht
  rw [pairing_kernel _ _ _ _ h.dim hs] at hf
  exact hf

end
end Landau.Velocity.ArticleFlow
