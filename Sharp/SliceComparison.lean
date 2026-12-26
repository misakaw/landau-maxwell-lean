module
public import Sharp.BarrierObstruction
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem proxy_le {d : ℕ} {t : ℝ} (hd : 2 ≤ d) (ht : 0 < t)
    {T I : Fin d → ℝ} (hw : SliceBounds t T I) :
    signedProxy t T I ≤ 3+1/(2*order d) := by
  obtain ⟨hT,htr,hi,hf⟩ := hw
  have hq := order_pos hd
  have hr := thermalFactor_pos d t
  have hu := thermal_strict hd ht
  have ha := sub_pos.mpr hu
  have hk := mul_pos (heatRatio_pos hd t) (sq_pos_of_pos (scale_range ht).1)
  have hb : ∀ i, heatRatio d t*scale t^2*I i ≤ 1 := by
    intro i
    have hx := hT i
    have hj : 0 ≤ I i := (by positivity : 0 ≤ 1/(1-thermalFactor d t+
      thermalFactor d t*T i)).trans (hi i)
    exact (mul_le_mul_of_nonneg_right (damped_clock hd ht.le) hj).trans (hf i)
  have hh := cold_cost hd hT htr (cold_trace hd hT htr hr.le hu hi) hk.le hb
  have he : (3+1/(2*order d))*order d = 3*(d:ℝ)-5/2 := by
    field_simp
    unfold order
    ring
  rw [signedProxy,div_le_iff₀ hq,he,Finset.mul_sum]
  refine le_trans ?_ (hh.trans (by linarith only [mul_nonneg hk.le hq.le]))
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)

/-- A comparison built only from the listed pointwise slice bounds and
    the signed source. The test allows a varying excess p at positive times. -/
def SliceComparison (d : ℕ) (M : ℝ) : Prop :=
  ∃ p g : ℝ → ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), p t ∈ Icc (0:ℝ) M ∧
    HasDerivAt (fun r => scale r * p r) (g t) t ∧
    ∀ T I : Fin d → ℝ, SliceBounds t T I →
      2*Real.exp (-2*t)*(signedProxy t T I - (p t)^2/(d:ℝ)) ≤ g t

theorem slice_comparison_iff {d : ℕ} {M : ℝ} (hd : 2 ≤ d) :
    SliceComparison d M ↔ offsetRoot d ≤ M := by
  constructor
  · rintro ⟨p,g,h⟩
    have hM : 0 ≤ M := by
      obtain ⟨x,hx⟩ := h.exists
      exact hx.1.1.trans hx.1.2
    apply extreme_barrier_floor hd hM (p := p) (g := g)
    filter_upwards [h,self_mem_nhdsWithin] with t hh ht
    obtain ⟨T,I,hw,he⟩ := proxy_attained hd ht
    rw [← he]
    exact ⟨hh.1,hh.2.1,hh.2.2 T I hw⟩
  intro h
  refine ⟨fun _ => offsetRoot d, fun t => 2*Real.exp (-2*t)*offsetRoot d, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hs : HasDerivAt scale (2*Real.exp (-2*t)) t := by
    unfold scale
    convert (((hasDerivAt_id' t).const_mul (-2)).exp.const_sub 1) using 1
    ring
  refine ⟨⟨(offsetRoot_pos hd).le,h⟩,hs.mul_const _,?_⟩
  intro T I hw
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [proxy_le hd ht hw,offsetRoot_eq hd]

end
end Landau.Sharp
