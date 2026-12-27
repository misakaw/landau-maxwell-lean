module
public import Sharp.ClockTangent
public import Sharp.ClockInitial
public import Sharp.AdvanceCovariance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y V : Ω → Space d}

/-- Identify the projection on the position for every law tangent, with
no extra smoothness of the trajectory. -/
theorem tangent_covariance (hv : MomentFlow ν) (ht : 0 < t) (hm : LawTangent P ν t Y V)
    (i : Fin d) :
    (∫ p, Y p i*V p i ∂P) = varianceRate ν t i / 2 := by
  obtain ⟨hy,hv',W,hw,he⟩ := hm
  have hc := (hv.normal t ht.le)
  have hY := (hc.velocity i).comp_measurePreserving hy
  have hs : ∀ᶠ h in 𝓝[≠] (0:ℝ), MemLp (fun p => W h p i) 2 P := by
    filter_upwards [hw,clock_event ht zero_lt_one] with h hh hh'
    have hZ := ((hv.normal _ hh'.2.1.le).velocity i).comp_measurePreserving hh
    convert (hZ.sub hY).const_mul h⁻¹ using 1
    funext p
    simp [travel,hh'.1]
  have h₁ := scalar_pair_limit (w := fun h p => W h p i) hY (hv' i) hs (he i)
  have h₂ := scalar_speed_limit (w := fun h p => W h p i) (hv' i) hs (he i)
  have h₀ : Tendsto (fun h : ℝ => h) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₃ := (h₁.const_mul 2).add (h₀.mul h₂)
  rw [zero_mul,add_zero] at h₃
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm]
  refine tendsto_nhds_unique ((h₃.mono_left (nhdsGT_le_nhdsNE _)).congr' ?_)
    (variance_slope hv ht i)
  have hu := (hc.mean_second i).preserving hy
  filter_upwards [hw.filter_mono (nhdsGT_le_nhdsNE _),hs.filter_mono (nhdsGT_le_nhdsNE _),
    self_mem_nhdsWithin] with h hh hk h'
  have hp : 0 < h := h'
  have hz := ((hv.normal _ (add_pos ht hp).le).mean_second i).preserving hh
  have hm₁ : Mean P (∫ p, Y p i*W h p i ∂P) (fun p => Y p i*W h p i) :=
    ⟨hY.integrable_mul hk,rfl⟩
  have hm₂ : Mean P (∫ p, (W h p i)^2 ∂P) (fun p => (W h p i)^2) :=
    ⟨hk.integrable_sq,rfl⟩
  exact ((hm₁.scale 2).add (hm₂.scale h)).eq ((hz.sub hu).div h) (by
    intro p
    simp only [travel]
    field_simp
    ring)

variable [NeZero d]

theorem clock_speed_label (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ht : 0 < t) {V : World d → Space d} (i : Fin d)
    (hm : MemLp (fun p => V p i) 2 (E.P.prod μ))
    (hl : Tendsto (fun h => ∫ p, (clockQuot E μ t h p i - V p i)^2 ∂E.P.prod μ)
      (𝓝[≠] (0:ℝ)) (𝓝 0)) :
    (∫ p, p.2 i * V p i ∂E.P.prod μ) = -2*Real.exp (-2*t)*diagonal μ i := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  have hh := clock_event ht zero_lt_one
  have hp := scalar_pair_limit (w := fun h p => clockQuot E μ t h p i)
    (clock_label_mem E hs i) hm (hh.mono fun _ h => clockQuot_mem E hv he ht h.2.1 i) hl
  have hd : HasDerivAt (fun u => Real.exp (-2*u)*diagonal μ i)
      (-2*Real.exp (-2*t)*diagonal μ i) t := by
    apply ((((hasDerivAt_id' t).const_mul (-2)).exp).mul_const (diagonal μ i)).congr_deriv
    ring
  refine tendsto_nhds_unique hp (hd.tendsto_slope_zero.congr' ?_)
  filter_upwards [hh] with h h'
  have ha := clock_label_mean E hv he h'.2.1 i
  have hb := clock_label_mean E hv he ht i
  rw [smul_eq_mul,← ((ha.sub hb).scale h⁻¹).value]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp only [clockQuot,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    ring

#print axioms tangent_covariance
#print axioms clock_speed_label

end
end Landau.Sharp
