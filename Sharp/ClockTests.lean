module
public import Sharp.ClockTaylor
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y V : Ω → Space d} {φ : Space d → ℝ} {C : ℝ}

theorem clock_map_prob (hy : MeasurePreserving Y P μ) : IsProbabilityMeasure μ := by
  rw [← hy.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff hy.measurable.aemeasurable).mpr inferInstance

theorem clock_eval (hy : MeasurePreserving Y P μ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Mean P (pairing μ φ) (fun p => φ (Y p)) := by
  have := clock_map_prob hy
  exact (show Mean μ (pairing μ φ) φ from
    ⟨hφ.integrable_of_hasCompactSupport hc,rfl⟩).preserving hy

theorem clock_gradient (hy : MeasurePreserving Y P μ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin d) :
    MemLp (fun p => D i φ (Y p)) 2 P := by
  have := clock_map_prob hy
  exact ((smooth_D i hφ).continuous.memLp_of_hasCompactSupport
    (p := 2) (μ := μ) (hc.fderiv_apply ℝ _)).comp_measurePreserving hy

theorem clock_test_error (hy : MeasurePreserving Y P (ν t)) (hh : 0 < h)
    (hz : MeasurePreserving (travel Y V h) P (ν (t+h)))
    (hm : ∀ i, MemLp (fun p => V p i) 2 P)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hk : ∀ x v : Space d, ∀ h : ℝ, 0 < h →
      |φ (x+h • v) - φ x - h*(∑ i, D i φ x*v i)| ≤ h^2*C*r2 v) :
    |(pairing (ν (t+h)) φ-pairing (ν t) φ)/h - workPair P φ Y V| ≤ h*C*speedSq P V := by
  have ht (i : Fin d) : Mean P (∫ p, D i φ (Y p) * V p i ∂P)
      (fun p => D i φ (Y p)*V p i) :=
    ⟨(clock_gradient hy hφ hc i).integrable_mul (hm i),rfl⟩
  have hw := ((clock_eval hz hφ.continuous hc).sub
    (clock_eval hy hφ.continuous hc)).sub ((Mean.univ ht).scale h)
  have hb := (clock_sum_sq hm).scale (h^2*C)
  have hs : |pairing (ν (t+h)) φ - pairing (ν t) φ - h*workPair P φ Y V| ≤
      h^2*C*speedSq P V := by
    rw [← hb.value]
    change |pairing (ν (t+h)) φ - pairing (ν t) φ -
      h*(∑ i, ∫ p, D i φ (Y p)*V p i ∂P)| ≤ _
    rw [← hw.value,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hb.integrable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hk (Y p) (V p) _ hh
  rw [← mul_le_mul_iff_right₀ hh,← abs_of_pos hh,← abs_mul,abs_of_pos hh,
    mul_sub,mul_div_cancel₀ _ hh.ne']
  exact hs.trans_eq (by ring)

theorem tangent_test {k : ℝ} (hy : LawTangent P ν t Y V)
    (ht : 0 < t) (hs : ∀ u, 0 < u → SecondMoments (ν u))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hd : HasDerivAt (fun u => pairing (ν u) φ) k t) :
    k = workPair P φ Y V := by
  obtain ⟨hY,hV,W,hw,he⟩ := hy
  obtain ⟨C,hC⟩ := clock_taylor hφ hc
  have hm : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ i, MemLp (fun p => W h p i) 2 P := by
    filter_upwards [hw,clock_event ht zero_lt_one] with h hz hh
    intro i
    have ha := ((hs _ hh.2.1).velocity i).comp_measurePreserving hz
    have hb := ((hs _ ht).velocity i).comp_measurePreserving hY
    convert (ha.sub hb).const_mul h⁻¹ using 1
    funext p
    simp [travel,hh.1]
  have h₁ : Tendsto (fun h => workPair P φ Y (W h)) (𝓝[≠] (0:ℝ))
      (𝓝 (workPair P φ Y V)) := tendsto_finsetSum Finset.univ fun i _ =>
    scalar_pair_limit (w := fun h p => W h p i) (clock_gradient hY hφ hc i)
      (hV i) (hm.mono fun _ h => h i) (he i)
  have h₂ : Tendsto (fun h => speedSq P (W h)) (𝓝[≠] (0:ℝ))
      (𝓝 (speedSq P V)) := tendsto_finsetSum Finset.univ fun i _ =>
    scalar_speed_limit (w := fun h p => W h p i) (hV i) (hm.mono fun _ h => h i) (he i)
  have h₀ : Tendsto (fun h : ℝ => h) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (hd.tendsto_slope_zero.sub h₁).abs
  have hu := (h₀.mul_const C).mul h₂
  rw [zero_mul,zero_mul] at hu
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto (hl.mono_left (nhdsGT_le_nhdsNE _))
    (hu.mono_left (nhdsGT_le_nhdsNE _)) ?_
  filter_upwards [hw.filter_mono (nhdsGT_le_nhdsNE _),hm.filter_mono (nhdsGT_le_nhdsNE _),
    self_mem_nhdsWithin] with h hz hi h'
  simpa only [smul_eq_mul,div_eq_inv_mul] using
    clock_test_error hY (show 0 < h from h') hz hi hφ hc hC

#print axioms tangent_test

end
end Landau.Sharp
