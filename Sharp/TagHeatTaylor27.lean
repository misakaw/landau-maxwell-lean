module
public import Sharp.ChordTaylor
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Chord
variable {φ : Space d → ℝ} {w : ℝ → Space d} {w' : Space d}

theorem tag_translation_bound {K : ℝ} (hr : Remainder φ (fun y i => D i φ y) K)
    (v z x : Space d) {r : ℝ} (hne : r ≠ 0) {B : Space d}
    (hb : ∀ i, ‖D i φ x‖ ≤ B i) :
    |(φ (x+r • v) - φ x)/r - ∑ i, z i * D i φ x| ≤
      |r| * K*r2 v + ∑ i, |v i - z i| * B i := by
  have hx := hr x (r • v)
  rw [pair_smul,r2_smul] at hx
  have ha : |(φ (x+r • v) - φ x)/r - pairV (fun i => D i φ x) v| ≤
      |r| * K*r2 v := by
    rw [div_sub' hne,abs_div,div_le_iff₀ (abs_pos.mpr hne)]
    rw [show |r| * K*r2 v*|r| = K*|r|^2*r2 v by ring,sq_abs,mul_assoc K]
    exact hx
  refine (abs_sub_le _ (pairV (fun i => D i φ x) v) _).trans (add_le_add ha ?_)
  rw [pairV,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_comm (D i φ x),← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hb i) (abs_nonneg _)

theorem tag_uniform_translation (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hw : HasDerivAt w w' t) :
    TendstoUniformly (fun s x => (φ (x + w s) - φ (x + w t)) / (s-t))
      (fun x => ∑ i, w' i * D i φ (x + w t)) (𝓝[≠] t) := by
  obtain ⟨K,_,hr⟩ := compact_remainder hφ hc
  choose B hB using fun i => (hc.fderiv_apply ℝ (e i)).exists_bound_of_continuous
    (smooth_D i hφ).continuous
  let v := slope w t
  let g := fun z : ℝ × Space d => |z.1-t| * K*r2 z.2 + ∑ i, |z.2 i-w' i| * B i
  have hg : Continuous g := by
    unfold g r2
    fun_prop
  have hl : Tendsto (fun s => g (s,v s)) (𝓝[≠] t) (𝓝 0) := by
    have hx := (hg.tendsto (t,w')).comp
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))).prodMk_nhds
        hw.tendsto_slope)
    simpa only [Function.comp_def,id_eq,g,v,sub_self,abs_zero,zero_mul,Finset.sum_const_zero,
      add_zero] using hx
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with s hs hst
  have hn : s-t ≠ 0 := sub_ne_zero.mpr (show s ≠ t from hst)
  intro x
  have hb := tag_translation_bound hr (v s) w' (x+w t) hn (fun i => hB i _)
  have he : x+w t+(s-t) • v s = x+w s := by
    rw [show v s = (s-t)⁻¹ • (w s-w t) from slope_def_module w t s,
      smul_inv_smul₀ hn,add_assoc,add_sub_cancel]
  rw [he] at hb
  rw [Real.dist_eq,abs_sub_comm]
  exact hb.trans_lt hs

#print axioms tag_uniform_translation

end
end Landau.Sharp
