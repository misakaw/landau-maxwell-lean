module

public import Landau.LocalCompactness

@[expose] public section

/-! Completeness of L¹ yields a nonnegative representative of the limit.
A common moment bound passes by Fatou along an almost-everywhere convergent subsequence. -/

namespace Landau.Velocity.LocalLimit
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {d : ℕ} {C B R ε : ℝ} {f g u : Space d → ℝ}

variable {ι : Type*} {l : Filter ι} {F G : ι → Space d → ℝ}

open scoped Classical

abbrev LOne (d : ℕ) := Lp ℝ 1 (volume : Measure (Space d))
def inL1 (f : Space d → ℝ) : LOne d := if h : Integrable f then h.toL1 f else 0

theorem coe_inL1 (hf : Integrable f) : ⇑(inL1 f) =ᵐ[volume] f := by
  rw [inL1,dite_eq_left_of_eq_true (eq_true hf)]
  exact hf.coeFn_toL1

theorem dist_gap (hf : Integrable f) (hg : Integrable g) :
    dist (inL1 f) (inL1 g) = gap f g := by
  rw [L1.dist_eq_integral_dist,gap]
  apply integral_congr_ae
  filter_upwards [coe_inL1 hf,coe_inL1 hg] with x hx hy
  rw [hx,hy,Real.dist_eq]

theorem cauchy_limit [l.NeBot] (hf : ∀ᶠ i in l, Density (F i))
    (hc : ∀ ε > 0, ∀ᶠ z : ι × ι in l ×ˢ l, gap (F z.1) (F z.2) < ε) :
    ∃ f, Density f ∧ Tendsto (fun i => gap (F i) f) l (𝓝 0) := by
  have hu : Cauchy (map (fun i => inL1 (F i)) l) := by
    refine cauchy_map_iff.mpr ⟨inferInstance,Metric.uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩
    intro ε he
    filter_upwards [hc ε he,hf.prod_mk hf] with z hz h
    change dist (inL1 (F z.1)) (inL1 (F z.2)) < ε
    rw [dist_gap h.1.integrable h.2.integrable]
    exact hz
  obtain ⟨w,hw⟩ := cauchy_map_iff_exists_tendsto.mp hu
  let u : Space d → ℝ := fun x => |w x|
  have hi := L1.integrable_coeFn w
  refine ⟨u,⟨hi.abs,fun x => abs_nonneg _⟩,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hw ε he,hf] with i hx h
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (gap_nonneg _ _)]
  rw [L1.dist_eq_integral_dist] at hx
  refine lt_of_le_of_lt ?_ hx
  refine integral_mono_ae (h.integrable.sub' hi.abs).abs
    (((L1.integrable_coeFn _).sub' hi).norm.congr
      (ae_of_all _ fun x => (dist_eq_norm _ _).symm)) ?_
  filter_upwards [coe_inL1 h.integrable] with x ha
  rw [ha,Real.dist_eq]
  exact (show |F i x-u x| ≤ |F i x-w x| by
    rw [show u x = |w x| from rfl,← abs_of_nonneg (h.nonneg x)]
    exact (abs_abs_sub_abs_le _ _).trans (by rw [abs_of_nonneg (h.nonneg x)]))

theorem extract {P : ι → Prop} [l.IsCountablyGenerated] [l.NeBot] (hp : ∀ᶠ i in l, P i) :
    ∃ u : ℕ → ι, Tendsto u atTop l ∧ ∀ n, P (u n) := by
  obtain ⟨v,hv⟩ := exists_seq_tendsto l
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hv.eventually hp)
  exact ⟨fun k => v (k+n),hv.comp (tendsto_add_atTop_nat n),fun k => hn _ (by omega)⟩

theorem limit_ae {F : ℕ → Space d → ℝ} (hf : Density f) (hF : ∀ n, Density (F n))
    (h : Tendsto (fun n => gap (F n) f) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, ∀ᵐ x ∂volume, Tendsto (fun n => F (u n) x) atTop (𝓝 (f x)) := by
  have hi : Tendsto (fun n => eLpNorm (F n - f) 1 volume) atTop (𝓝 0) := by
    have he (n : ℕ) : eLpNorm (F n - f) 1 volume = ENNReal.ofReal (gap (F n) f) := by
      have hv := (hF n).integrable.sub hf.integrable
      rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hv]
      simp only [gap,Pi.sub_apply,Real.norm_eq_abs]
    simp_rw [he]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  obtain ⟨u,_,hu⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hi).exists_seq_tendsto_ae
  exact ⟨u,hu⟩

end
end Landau.Velocity.LocalLimit
