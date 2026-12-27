module
public import Sharp.ClockRectangle
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


def clockFilter : Filter (ℝ × ℝ) := (𝓝[≠] (0:ℝ)) ×ˢ (𝓝[≠] (0:ℝ))

theorem clock_event (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), h ≠ 0 ∧ 0 < t+h ∧ |h| < δ := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht' : Tendsto (fun h : ℝ => t+h) (𝓝[≠] (0:ℝ)) (𝓝 t) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := t)).add hid
  have he : ∀ᶠ h in 𝓝[≠] (0:ℝ), |h| < δ := by
    exact (Metric.tendsto_nhds.mp hid δ hδ).mono (by simp)
  filter_upwards [self_mem_nhdsWithin,ht'.eventually (lt_mem_nhds ht),he] with x hx hx' hx''
  exact ⟨hx,hx',hx''⟩

theorem clock_rect_integral {f p q : ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0:ℝ) 1, ∀ a b, 0 < a → 0 < b →
      HasDerivAt (fun u => f u b x) (p a b x) a)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, ∀ a b, 0 < a → 0 < b →
      HasDerivAt (fun u => p a u x) (q a b x) b)
    (hc : clockCont f) (hq : clockCont q) (ht : 0 < t) :
    Tendsto (fun z : ℝ × ℝ =>
      clockRect (fun a b => ∫ x in (0:ℝ)..1, f a b x) t z.1 z.2)
        clockFilter (𝓝 (∫ x in (0:ℝ)..1, q t t x)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := hq.near ht (half_pos hε)
  have he := clock_event ht hδ
  unfold clockFilter
  filter_upwards [he.prod_mk he] with z hz
  rcases z with ⟨h,k⟩
  obtain ⟨⟨hh,hth,hhδ⟩,hk,htk,hkδ⟩ := hz
  let g := fun x => clockRect (fun a b => f a b x) t h k
  have hi : IntervalIntegrable g volume 0 1 :=
    (((hc.line hth htk).sub (hc.line hth ht)).sub
      ((hc.line ht htk).sub (hc.line ht ht))).div_const (h*k)
  have hg : (∫ x in (0:ℝ)..1, g x) = clockRect (fun a b =>
      ∫ x in (0:ℝ)..1, f a b x) t h k := by
    unfold g clockRect
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub ((hc.line hth htk).sub (hc.line hth ht))
        ((hc.line ht htk).sub (hc.line ht ht)),
      intervalIntegral.integral_sub (hc.line hth htk) (hc.line hth ht),
      intervalIntegral.integral_sub (hc.line ht htk) (hc.line ht ht)]
  dsimp only
  rw [← hg,dist_eq_norm,← intervalIntegral.integral_sub hi (hq.line ht ht)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) ?_)
    (by simpa using half_lt_self hε)
  intro x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  obtain ⟨a,b,_,_,ha,hb,hg'⟩ := clock_rect_point
    (f := fun a b => f a b x) (p := fun a b => p a b x) (q := fun a b => q a b x)
    (hf x hx') (hp x hx') ht hh hk hth htk
  rw [Real.norm_eq_abs,show g x = _ from hg']
  exact (hu a b x (ha.trans_lt hhδ) (hb.trans_lt hkδ) hx').le

#print axioms clock_rect_integral

end
end Landau.Sharp
