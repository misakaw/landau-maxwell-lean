module

public import Landau.JQHLExistence

@[expose] public section

/-! At a continuous density the Borel representative agrees pointwise,
including at the initial time. This preserves smoothness and positivity
of the witnesses for sharpness and for the production supremum. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Metric
variable {ρ : Space d → ℝ} {f : ℝ → Space d → ℝ}

theorem resolution_pos (n : ℕ) : 0 < resolution n := by unfold resolution; positivity

theorem ball_volume_pos (x : Space d) (n : ℕ) :
    0 < volume.real (closedBall x (resolution n)) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume x (resolution_pos n)).ne'
    measure_closedBall_lt_top.ne

theorem Density.ball_average (hf : Density ρ) (x : Space d) (hc : ContinuousAt ρ x) :
    Tendsto (fun n => (∫ y in closedBall x (resolution n), ρ y) /
        volume.real (closedBall x (resolution n))) atTop (𝓝 (ρ x)) := by
  have hr : Tendsto resolution atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    obtain ⟨R,hR,he⟩ := (nhds_basis_closedBall (x := x)).mem_iff.mp
      (hc (Ioi_mem_nhds hb))
    filter_upwards [hr.eventually_lt_const hR] with n hn
    refine hab.trans_le ((le_div_iff₀ (ball_volume_pos x n)).mpr ?_)
    rw [mul_comm,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
      hf.integrable.integrableOn measurableSet_closedBall
      (fun y hy => (show b < ρ y from he (closedBall_subset_closedBall hn.le hy)).le)
  intro a ha
  obtain ⟨b,hb,hba⟩ := exists_between ha
  obtain ⟨R,hR,he⟩ := (nhds_basis_closedBall (x := x)).mem_iff.mp
    (hc (Iio_mem_nhds hb))
  filter_upwards [hr.eventually_lt_const hR] with n hn
  refine lt_of_le_of_lt ((div_le_iff₀ (ball_volume_pos x n)).mpr ?_) hba
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on hf.integrable.integrableOn (integrableOn_const measure_closedBall_lt_top.ne)
    measurableSet_closedBall (fun y hy => (show ρ y < b from he (closedBall_subset_closedBall hn.le hy)).le)

theorem Density.ballDensity_eq (hf : Density ρ) (he : ν t = densityMeasure ρ) (ht : 0 ≤ t)
    (hc : Continuous ρ) : ballDensity ν t = ρ := by
  funext x
  have hh := ENNReal.tendsto_ofReal (hf.ball_average x hc.continuousAt)
  have hm : Tendsto (fun n => ν (max 0 t) (closedBall x (resolution n)) /
      volume (closedBall (0 : Space d) (resolution n))) atTop (𝓝 (ENNReal.ofReal (ρ x))) := by
    apply hh.congr'
    refine Eventually.of_forall fun n => ?_
    simp only [max_eq_right ht,he,hf.set_mass measurableSet_closedBall]
    rw [ENNReal.ofReal_div_of_pos (ball_volume_pos x n),measureReal_def,
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,volume.addHaar_closedBall_center x]
  rw [ballDensity,hm.liminf_eq,ENNReal.toReal_ofReal (hf.nonneg x)]

theorem DensitySolution.initialValue (h : DensitySolution f)
    (hc : ∀ t, 0 ≤ t → Continuous (f t)) : JQHL.InitialValue f (f 0) := by
  refine ⟨JQHL.of_density h,.rfl,h.weakEq.measurable_density.aemeasurable.congr ?_⟩
  have ht : ∀ᵐ p : ℝ × Space d ∂((volume.restrict (Ici 0)).prod volume), 0 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)
  filter_upwards [ht] with p hp
  exact congrFun ((h.slices _ hp).ballDensity_eq (ν := densityPath f) rfl hp (hc _ hp)) p.2

theorem sharp_interval_jqhl {s m c : ℝ} (hd : 2 ≤ d) (hm : 0 < m) (hs : 0 ≤ s) (hst : s < t)
    (hc : c < Real.exp (-2*m*(t-s))) :
    ∃ f : ℝ → Space d → ℝ, JQHL.InitialValue f (f 0) ∧ SmoothRadial f ∧ (∫ x, f 0 x) = m ∧
      0 < closedD (f s) ∧ ENNReal.ofReal c * closedD (f s) < closedD (f t) := by
  obtain ⟨f,h,hr,hm',hp,hu⟩ := sharp_interval hd hm hs hst hc
  exact ⟨f,h.initialValue (fun _ ht => (hr.smooth _ ht).continuous),hr,
    (h.slices _ le_rfl).mass_eq.symm.trans hm',hp,hu⟩

end
end Landau.Velocity
