module

public import Landau.Paper
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

namespace Landau.Velocity.ArticleFlow
open Filter Topology Set
noncomputable section

private theorem exists_vertical_mvt {F G : ℝ → ℝ → ℝ} {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hut : u ≠ t)
    (hb : ∀ u, 0 < u → ∀ v, 0 < v → HasDerivAt (F u) (G u v) v) :
    ∃ w ∈ Ioo (min t u) (max t u), slope (F u) t u = G u w := by
  rcases lt_or_gt_of_ne (Ne.symm hut) with htu | hut'
  · have hcont : ContinuousOn (F u) (Icc t u) :=
      continuousOn_of_forall_continuousAt fun v hv =>
        (hb u hu v (lt_of_lt_of_le ht hv.1)).continuousAt
    have hderiv : ∀ v ∈ Ioo t u, HasDerivAt (F u) (G u v) v :=
      fun v hv => hb u hu v (lt_trans ht hv.1)
    obtain ⟨w, hw, hsl⟩ := exists_hasDerivAt_eq_slope (F u) (G u) htu hcont hderiv
    refine ⟨w, ?_, ?_⟩
    · simpa [min_eq_left htu.le, max_eq_right htu.le] using hw
    · rw [slope_def_field]
      exact hsl.symm
  · have hu' : u < t := hut'
    have hcont : ContinuousOn (F u) (Icc u t) :=
      continuousOn_of_forall_continuousAt fun v hv =>
        (hb u hu v (lt_of_lt_of_le hu hv.1)).continuousAt
    have hderiv : ∀ v ∈ Ioo u t, HasDerivAt (F u) (G u v) v :=
      fun v hv => hb u hu v (lt_trans hu hv.1)
    obtain ⟨w, hw, hsl⟩ := exists_hasDerivAt_eq_slope (F u) (G u) hu' hcont hderiv
    refine ⟨w, ?_, ?_⟩
    · simpa [min_eq_right hu'.le, max_eq_left hu'.le] using hw
    · rw [slope_comm, slope_def_field]
      exact hsl.symm

theorem diagonal_derivative {F G : ℝ → ℝ → ℝ} {t a : ℝ}
    (ht : 0 < t)
    (ha : HasDerivAt (fun u => F u t) a t)
    (hb : ∀ u, 0 < u → ∀ v, 0 < v → HasDerivAt (F u) (G u v) v)
    (hg : ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) (t, t)) :
    HasDerivAt (fun u => F u u) (a + G t t) t := by
  let w : ℝ → ℝ := fun u =>
    if hu : 0 < u then
      if hut : u ≠ t then Classical.choose (exists_vertical_mvt ht hu hut hb) else t
    else t
  have hw (u : ℝ) (hu : 0 < u) (hut : u ≠ t) :
      w u ∈ Ioo (min t u) (max t u) ∧ slope (F u) t u = G u (w u) := by
    simpa [w, hu, hut] using Classical.choose_spec (exists_vertical_mvt ht hu hut hb)
  have hbound : ∀ u, dist (w u) t ≤ dist u t := by
    intro u
    by_cases hu : 0 < u
    · by_cases hut : u ≠ t
      · have hw' := hw u hu hut
        rcases le_total t u with htu | hut'
        · have htw : t ≤ w u := by
            have := hw'.1.1
            simpa [min_eq_left htu, max_eq_right htu] using this.le
          have hwu : w u ≤ u := by
            have := hw'.1.2
            simpa [min_eq_left htu, max_eq_right htu] using this.le
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htw),
            abs_of_nonneg (sub_nonneg.mpr htu)]
          exact sub_le_sub_right hwu t
        · have huw : u ≤ w u := by
            have := hw'.1.1
            simpa [min_eq_right hut', max_eq_left hut'] using this.le
          have hwt : w u ≤ t := by
            have := hw'.1.2
            simpa [min_eq_right hut', max_eq_left hut'] using this.le
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hwt),
            abs_of_nonpos (sub_nonpos.mpr hut')]
          linarith
      · have heq : u = t := by simpa using hut
        subst u
        simp [w, ht]
    · simp [w, hu]
  have hid : Tendsto (fun u : ℝ => u) (𝓝[≠] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdist : Tendsto (fun u : ℝ => dist u t) (𝓝[≠] t) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => t) (𝓝[≠] t) (𝓝 t) := tendsto_const_nhds
    simpa using hid.dist hconst
  have hwlim : Tendsto w (𝓝[≠] t) (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) hbound hdist
  have hpair : Tendsto (fun u : ℝ => (u, w u)) (𝓝[≠] t) (𝓝 (t, t)) :=
    hid.prodMk_nhds hwlim
  have hGlim : Tendsto (fun u : ℝ => G u (w u)) (𝓝[≠] t) (𝓝 (G t t)) := by
    change Tendsto ((fun p : ℝ × ℝ => G p.1 p.2) ∘ fun u : ℝ => (u, w u))
      (𝓝[≠] t) (𝓝 (G t t))
    exact hg.tendsto.comp hpair
  have hvert : Tendsto (fun u : ℝ => slope (F u) t u) (𝓝[≠] t) (𝓝 (G t t)) := by
    apply hGlim.congr'
    have hpos : ∀ᶠ u in 𝓝[≠] t, 0 < u := by
      have hi : ∀ᶠ u : ℝ in 𝓝 t, u ∈ Ioi (0 : ℝ) := Ioi_mem_nhds ht
      filter_upwards [hi.filter_mono nhdsWithin_le_nhds] with u hu
      exact hu
    filter_upwards [hpos, eventually_mem_nhdsWithin] with u hu hut
    exact (hw u hu (by simpa using hut)).2.symm
  have hsum : Tendsto
      (fun u : ℝ => slope (fun u => F u u) t u)
      (𝓝[≠] t) (𝓝 (a + G t t)) := by
    apply (ha.tendsto_slope.add hvert).congr
    intro u
    by_cases hut : u = t
    · subst u
      simp
    · rw [slope_def_field, slope_def_field, slope_def_field]
      field_simp [sub_ne_zero.mpr hut]
      ring
  exact hasDerivAt_iff_tendsto_slope.mpr hsum

end
end Landau.Velocity.ArticleFlow
