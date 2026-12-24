module

public import SemanticAudit.Decay

@[expose] public section

/-! Right continuity of the closed dissipation, including infinite initial dissipation.
The recovery bound is used uniformly near the time in question. This conclusion
does not follow from exponential decay alone. -/

namespace Landau.Velocity.ArticleTrace
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Landau.Dynamics
variable {d : ℕ} {ρ : Space d → ℝ} {f : ℝ → Space d → ℝ}
  {ν : Curve d} {κ r s t : ℝ}

/-- The loss in the coordinate derivatives is uniform when all diffusivities
are at least κ. The rotation derivatives lose no factor. -/
def overhead (κ r s : ℝ) := 1 + s / (r^2 * κ)

theorem overhead_pos (hk : 0 < κ) (hrs : Rescaling r s) : 0 < overhead κ r s := by
  have hr := hrs.1
  have hs := hrs.2.1
  unfold overhead
  positivity

theorem channel_bound (hd : 2 ≤ d) {M : Fin d → ℝ}
    (hk : 0 < κ) (hm : ∀ i, κ ≤ M i) (hrs : Rescaling r s)
    (c : Channel d) (u : ℝ) (hu : 0 ≤ u) :
    weights (smoothedCoeff M r s) (order d) c * (u / channelFactor r c) ≤
      overhead κ r s * (weights M (order d) c * u) := by
  have hr := hrs.1
  have hs := hrs.2.1
  rcases c with i | ⟨i,j⟩
  · simp only [weights, smoothedCoeff, channelFactor, overhead]
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg hs.le hu) (sub_nonneg.mpr (hm i))]
  · simp only [weights, channelFactor, div_one]
    have hq := order_pos hd
    exact le_mul_of_one_le_left (by positivity)
      (by unfold overhead; exact le_add_of_nonneg_right (by positivity))

theorem F_mix_upper (h : Density ρ) (hn : Standard (densityMeasure ρ))
    (hd : 2 ≤ d) (hk : 0 < κ) (hm : ∀ i, κ ≤ diffusivity (densityMeasure ρ) i)
    (n : ℕ) :
    closedF (regDensity ρ n) ≤
      ENNReal.ofReal (overhead κ (regR n) (regS n)) * closedF ρ := by
  have hr := rescaling_reg n
  have hp := overhead_pos hk hr
  by_cases he : closedF ρ = ⊤
  · rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
    exact le_top
  obtain ⟨G, hg, hi⟩ := exists_finite_gradient he
  have hc := hn.component_mem hd (density_ac _) hg hi
  have hb := hn.recovery_upper hd hr (hn.prepared_mix _ hr.2.1) (h.bounds hn G hg hc n)
  refine hb.trans ?_
  rw [hn.weighted_sum hd hg hc, ← ENNReal.ofReal_mul hp.le, Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun c _ =>
    channel_bound hd hk hm hr c (componentEnergy G c)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)))

theorem overhead_limit (hk : 0 < κ) :
    Tendsto (fun n => ENNReal.ofReal (overhead κ (regR n) (regS n))) atTop (𝓝 1) := by
  have h := tendsto_regS.div ((tendsto_regR.pow 2).mul_const κ)
    (by positivity : (1 : ℝ)^2 * κ ≠ 0)
  have hl := ENNReal.tendsto_ofReal (h.const_add 1)
  simpa only [overhead, zero_div, add_zero, ENNReal.ofReal_one] using! hl

/-- The positive lower bound is a consequence of the density assumption at
the one time in question and moment continuity, without assuming ellipticity. -/
theorem local_lower (h : MomentFlow (densityPath f)) (ht : 0 ≤ t) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ u in 𝓝[>] t, ∀ i, κ ≤ diffusivity (densityPath f u) i := by
  have hn : Standard (densityMeasure (f t)) := h.normal t ht
  have ha : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ i, v < diffusivity (densityPath f t) i :=
    eventually_all.mpr fun i => (eventually_lt_nhds
      (hn.diffusivity_pos i h.dim (density_ac (f t)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨κ, hpos, hk⟩ := ((show ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v from self_mem_nhdsWithin).and ha).exists
  refine ⟨κ, hpos, eventually_all.mpr fun i => ?_⟩
  have hf := (h.coefficient_cont i t ht).tendsto.mono_left
    (nhdsWithin_mono t (show Ioi t ⊆ Ici (0 : ℝ) from fun _ hu => ht.trans (le_of_lt hu)))
  exact (hf.eventually (lt_mem_nhds (hk i))).mono fun _ hu => le_of_lt hu

theorem F_mix_cont (h : MomentFlow (densityPath f)) (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun u => closedF (regDensity (f u) n)) (𝓝[>] t)
      (𝓝 (closedF (regDensity (f t) n))) := by
  have hr := rescaling_reg n
  have hb : t < t + 1 := lt_add_one _
  have hac := ((h.smoothed hr ht).differential hb.le
    (fun _ => planar_spectral_estimate)).ac.continuousOn
  rw [uIcc_of_le hb.le] at hac
  have hl := (hac t (left_mem_Icc.mpr hb.le)).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hb))
  have he (u : ℝ) (hu : 0 ≤ u) : closedF (regDensity (f u) n) =
      ENNReal.ofReal (along (flowCoeff (densityPath f) (regR n) (regS n))
        (flowLog (densityPath f) (regR n) (regS n)) u + d) :=
    (h.normal u hu).closedF_mix h.dim hr (h.prepared _ hr.2.1 hu)
  rw [he t ht]
  apply (ENNReal.tendsto_ofReal (hl.add_const (d : ℝ))).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (he u (ht.trans (le_of_lt hu))).symm

/-- Fixed-scale regularizations are continuous. Their loss tends to 1.
No finiteness assumption is made on the value being recovered. -/
theorem F_right_lower (h : MomentFlow (densityPath f)) (ht : 0 ≤ t)
    (hf : ∀ u, 0 ≤ u → Density (f u)) :
    closedF (f t) ≤ liminf (fun u => closedF (f u)) (𝓝[>] t) := by
  let L := liminf (fun u => closedF (f u)) (𝓝[>] t)
  obtain ⟨κ, hk, hm⟩ := local_lower h ht
  let C (n : ℕ) := ENNReal.ofReal (overhead κ (regR n) (regS n))
  have hu : Tendsto (fun n => C n * L) atTop (𝓝 L) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul (overhead_limit hk) (.inl one_ne_zero)
      (tendsto_const_nhds (x := L)) (.inr ENNReal.one_ne_top)
  refine le_of_tendsto_of_tendsto' ((hf t ht).closedF_limit (h.normal t ht) h.dim) hu ?_
  intro n
  have hmono : Monotone (fun x : ℝ≥0∞ => C n * x) :=
    fun _ _ hxy => mul_le_mul_right hxy _
  have hm' : C n * L = liminf (fun u => C n * closedF (f u)) (𝓝[>] t) :=
    hmono.map_liminf_of_continuousAt (fun u => closedF (f u))
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt
  rw [hm', ← (F_mix_cont h ht n).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hm, self_mem_nhdsWithin] with u hu htu
  have h0 := ht.trans (le_of_lt htu)
  exact F_mix_upper (hf u h0) (h.normal u h0) h.dim hk hu n

theorem standard_trace (h : DensitySolution f) (h₀ : Standard (densityPath f 0))
    (ht : 0 ≤ t) :
    Tendsto (fun u => closedD (f u)) (𝓝[>] t) (𝓝 (closedD (f t))) := by
  have hm := h.weakEq.momentFlow h₀
  have hF := F_right_lower hm ht h.slices
  have hp : Monotone (fun x : ℝ≥0∞ => x - ENNReal.ofReal d) :=
    fun _ _ hle => tsub_le_tsub_right hle _
  have hc (z : ℝ≥0∞) : ContinuousAt (fun x => x - ENNReal.ofReal d) z :=
    (ENNReal.tendsto_sub (.inr ENNReal.ofReal_ne_top)).comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have hl := hp hF
    dsimp only at hl
    rw [hp.map_liminf_of_continuousAt _ (hc _)] at hl
    rw [closedD_of_standard (hm.normal t ht)]
    refine hl.trans (liminf_le_liminf ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hn : Standard (densityMeasure (f u)) := hm.normal u (ht.trans (le_of_lt hu))
    exact (closedD_of_standard hn).symm.le
  · refine limsup_le_of_le (h := ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have htu : t < u := hu
    refine (h.sharp.exponential ht htu.le).trans ?_
    have hb : ENNReal.ofReal (Real.exp (-2 * initialMass f * (u-t))) ≤ 1 := by
      rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
      have hi : 0 < initialMass f := h.positive
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hi.le) (sub_nonneg.mpr htu.le)
    exact (mul_le_mul_left hb _).trans_eq (one_mul _)

theorem trace (h : DensitySolution f) (ht : 0 ≤ t) :
    Tendsto (fun u => closedD (f u)) (𝓝[>] t) (𝓝 (closedD (f t))) := by
  let m := initialMass f
  have hm : 0 < m := h.positive
  obtain ⟨P, hg, hs⟩ := h.normalize
  have hscale : Tendsto (fun u => m * u) (𝓝[>] t) (𝓝[>] (m*t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).const_mul m, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_lt_mul_of_pos_left hu hm
  let K := (ENNReal.ofReal (m⁻¹))^2
  have hk : K ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne'
  have hf : K ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have he (u : ℝ) (hu : 0 ≤ u) :
      K⁻¹ * closedD (P.densityFlow m⁻¹ f (m*u)) = closedD (f u) :=
    (congrArg (K⁻¹ * ·) (h.at_scaled_time P hu)).trans (ENNReal.inv_mul_cancel_left hk hf)
  have hlim := (standard_trace hg hs (mul_nonneg hm.le ht)).comp hscale
  have hl := ((ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr hk)).tendsto _).comp hlim
  rw [← he t ht]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact he u (ht.trans (le_of_lt hu))

end
end Landau.Velocity.ArticleTrace

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

theorem Weak.right_continuity (hw : Weak f f₀) (hd : 2 ≤ d) (ht : 0 ≤ t) :
    Tendsto (fun u => Dcl (f u)) (𝓝[>] t) (𝓝 (Dcl (f t))) := by
  rcases hw.mass_nonneg.eq_or_lt with he | hp
  · rw [(hw.vacuum hd he.symm ht).2]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hw.vacuum hd he.symm (ht.trans (le_of_lt hu))).2.symm
  have hi := (Paper.solution_iff hd).mp (weak_iff.mp hw)
  have hm : 0 < ∫ v, f 0 v := by rw [integral_congr_ae hw.initial]; exact hp
  have hden := hi.toSolution.asDensity hm
  have he (u : ℝ) (hu : 0 ≤ u) :
      Velocity.closedD (Velocity.JQHL.positivePart f u) = Dcl (f u) :=
    (Velocity.closedD_congr (hi.slices _ hu).ae).trans
      (Dcl_eq_closed (hw.slices _ hu)).symm
  rw [← he t ht]
  apply (Velocity.ArticleTrace.trace hden ht).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact he u (ht.trans (le_of_lt hu))

theorem Weak.initial_trace (hw : Weak f f₀) (hd : 2 ≤ d) :
    Tendsto (fun t => Dcl (f t)) (𝓝[>] (0 : ℝ)) (𝓝 (Dcl f₀)) := by
  rw [← hw.initial_value]
  exact hw.right_continuity hd le_rfl

end
end Article
