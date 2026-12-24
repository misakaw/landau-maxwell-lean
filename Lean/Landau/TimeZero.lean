module

public import Landau.TimeEquation

@[expose] public section

/-! Extension of a distributional time balance to zero. -/

namespace Landau.Velocity.TimeEquation
open MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {F G : ℝ → ℝ} {b : ℝ}

theorem time_exhaustion (b : ℝ) : (⋃ n, Icc (scale n) b) = Ioc 0 b := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨(scale_pos n).trans_le hn.1,hn.2⟩
  · intro hx
    obtain ⟨n,hn⟩ := (scale_tendsto.eventually (gt_mem_nhds hx.1)).exists
    exact ⟨n,le_of_lt hn,hx.2⟩

theorem monotone_exhaustion (b : ℝ) : Monotone (fun n => Icc (scale n) b) := by
  refine fun m n h => Icc_subset_Icc_left ?_
  unfold scale
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

variable (h : TimeEquation F G) (hc : ContinuousOn F (Ici 0))
include h hc

theorem measurable : AEStronglyMeasurable G (volume.restrict (Icc 0 b)) := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,← time_exhaustion b,
    aestronglyMeasurable_iUnion_iff]
  intro n
  by_cases hn : scale n ≤ b
  · exact (h.integrable hc (scale_pos n) hn).aestronglyMeasurable
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hn)]

theorem integrable_bound {C : ℝ} (hg : ∀ t ∈ Icc 0 b, ‖G t‖ ≤ C) :
    IntegrableOn G (Icc 0 b) := by
  exact (integrableOn_const (μ := volume) (s := Icc 0 b) (C := C)).mono'
    (h.measurable hc) ((ae_restrict_mem measurableSet_Icc).mono hg)

theorem balance_zero (hb : 0 ≤ b) (hg : IntegrableOn G (Icc 0 b)) :
    F b - F 0 = ∫ t in Icc 0 b, G t := by
  rcases hb.eq_or_lt with he|he
  · subst b
    simp
  have hi : IntegrableOn G (⋃ n, Icc (scale n) b) := by
    rw [time_exhaustion]
    exact hg.mono_set Ioc_subset_Icc_self
  have hl := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc)
    (monotone_exhaustion b) hi
  rw [time_exhaustion b,← integral_Icc_eq_integral_Ioc] at hl
  have hc₀ := (hc 0 (mem_Ici.mpr le_rfl)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨scale_tendsto,
      Eventually.of_forall (fun n => mem_Ici.mpr (scale_pos n).le)⟩)
  have hf := hc₀.const_sub (F b)
  exact tendsto_nhds_unique (hf.congr' ((scale_tendsto.eventually (gt_mem_nhds he)).mono
    (fun n hn => h.balance hc (scale_pos n) (le_of_lt hn)))) hl

end
end Landau.Velocity.TimeEquation
