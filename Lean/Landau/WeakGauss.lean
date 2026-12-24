module

public import Landau.ClipBound
public import Landau.TimeZero

@[expose] public section

/-! Passing from compactly supported tests to translated Gaussians. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem time_limit {F G : ℝ → ℝ} {A B : ℕ → ℝ → ℝ} {C : ℝ}
    (hc : ∀ n, ContinuousOn (A n) (Ici 0)) (hg : ContinuousOn G (Ioi 0))
    (he : ∀ n, TimeEquation (A n) (B n))
    (hb : ∀ n t, 0 ≤ t → ‖B n t‖ ≤ C)
    (hA : ∀ t, 0 ≤ t → Tendsto (fun n => A n t) atTop (𝓝 (F t)))
    (hB : ∀ t, 0 ≤ t → Tendsto (fun n => B n t) atTop (𝓝 (G t)))
    {t : ℝ} (ht : 0 < t) : HasDerivAt F (G t) t := by
  have h₀ := half_pos ht
  have ht' := half_lt_self ht
  have hbalance (x : ℝ) (hx : t/2 ≤ x) : F x - F (t/2) = ∫ y in Icc (t/2) x, G y := by
    have hi (n : ℕ) := (he n).integrable (hc n) h₀ hx
    have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc (t/2) x))
      (F := B) (f := G) (fun _ => C) (fun n => (hi n).aestronglyMeasurable) (integrable_const _)
      (fun n => (ae_restrict_mem measurableSet_Icc).mono fun y hy => hb n y (h₀.le.trans hy.1))
      ((ae_restrict_mem measurableSet_Icc).mono fun y hy => hB y (h₀.le.trans hy.1))
    have hF := (hA x (h₀.le.trans hx)).sub (hA _ h₀.le)
    exact tendsto_nhds_unique (hF.congr' (Eventually.of_forall fun n =>
      (he n).balance (hc n) h₀ hx)) hlim
  have hs : Icc (t/2) t ⊆ Ioi (0:ℝ) := fun _ hx => h₀.trans_le hx.1
  have hi := (hg.mono hs).intervalIntegrable_of_Icc (μ := volume) ht'.le
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hg.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hg.continuousAt (Ioi_mem_nhds ht))
  apply (hd.add_const (F (t/2))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht'] with x hx
  have hx' : t/2 ≤ x := le_of_lt hx
  rw [intervalIntegral.integral_of_le hx',← integral_Icc_eq_integral_Ioc,
    ← hbalance x hx',sub_add_cancel]

variable {d : ℕ} {f : Space d → ℝ} {x : Space d} {r : ℝ}
  {ν : Curve d} {M : Fin d → ℝ}

theorem Translated.pairing_decompose (hf : Translated x r f) (μ : Measure (Space d))
    [IsFiniteMeasure μ] (M : Fin d → ℝ) :
    pairing μ (backward M f) =
      (∑ i, M i * pairing μ (D i (D i f))) + pairing μ (backward 0 f) := by
  have hi (i : Fin d) : Integrable (fun y => M i*D i (D i f) y) μ :=
    (((hf.partialD i).partialD i).integrable μ).const_mul _
  dsimp only [pairing]
  simp_rw [fun y => backward_decompose M y f]
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i)) ((hf.backward_test 0).integrable μ),
    integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul]

namespace NormalizedWeak
variable (h : NormalizedWeak ν) (hf : Translated x r f)
include h hf

theorem pairing_cont (hm : ∀ i, ContinuousOn (fun t => diffusivity (ν t) i) (Ioi 0)) :
    ContinuousOn (fun t => pairing (ν t) (backward (diffusivity (ν t)) f)) (Ioi 0) := by
  have h₀ := ((hf.backward_test 0).at_weak h).mono Ioi_subset_Ici_self
  have h₁ (i : Fin d) := (hm i).mul
    ((((hf.partialD i).partialD i).at_weak h).mono Ioi_subset_Ici_self)
  have hu := (continuousOn_finsetSum Finset.univ fun i _ => h₁ i).add h₀
  refine hu.congr ?_
  intro t ht
  let _ := h.finite t (le_of_lt ht)
  exact hf.pairing_decompose _ _

theorem test_derivative (hm : ∀ i, ContinuousOn (fun t => diffusivity (ν t) i) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => pairing (ν s) f) (pairing (ν t) (backward (diffusivity (ν t)) f)) t := by
  obtain ⟨C,hC⟩ := hf.bound_clip
  have hc (n : ℕ) := h.cont _ (clip_smooth n hf.smooth).continuous (clip_compact n f)
  have he (n : ℕ) := h.backward_eq h.normal (clip_smooth n hf.smooth) (clip_compact n f)
  refine time_limit (C := C) hc (h.pairing_cont hf hm) he ?_ ?_ ?_ ht
  · intro n s hs
    let _ := (h.normal s hs).prob
    apply le_trans (norm_integral_le_of_norm_le (integrable_const C)
      (ae_of_all _ (hC _ ((h.normal s hs).allowed h.dim) n)))
    simp
  · intro s hs
    obtain ⟨_,_,hb⟩ := hf.bounded
    exact (h.cut_uniform hf.smooth.continuous hb).tendsto_at hs
  · intro s hs
    let _ := h.finite s hs
    exact hf.limit_backward_pair ((h.normal s hs).allowed h.dim)

end NormalizedWeak
end
end Landau.Velocity
