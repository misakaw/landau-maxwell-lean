module

public import SemanticAudit.Original
public import SemanticAudit.Restart
public import SemanticAudit.Profile
public import SemanticAudit.Rate

@[expose] public section

/-! Equivalence with the complete type of the earlier Lean theorem.
The change of variables works even for multipliers for which the estimate is false. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {s t m : ℝ}

/-- No exponential or known bound is used for this transfer. -/
theorem profile_iff (w : ℕ → ℝ → ℝ≥0∞) : InputBound w ↔ PairBound w := by
  constructor
  · intro hin d hd f₀ f hw s t hs hst
    rcases hw.mass_nonneg.eq_or_lt with he | hm
    · rw [(hw.vacuum hd he.symm (hs.trans hst)).2]
      exact zero_le
    have hr := hw.restart hd hs
    have hx := hw.mass_at hd hs
    have hp : 0 < mass (f s) := hx.symm ▸ hm
    obtain ⟨u₀,u,ha,hn,hu,he⟩ := hr.normalized_path hd hp
    have hδ := sub_nonneg.mpr hst
    have hzero := he 0 le_rfl
    have hend := he (t-s) hδ
    rw [mul_zero,add_zero,hu.initial_value] at hzero
    rw [add_sub_cancel] at hend
    have h := hin d hd u₀ ha hn u hu _ (mul_nonneg hp.le hδ)
    rw [hend,hzero,mul_assoc] at h
    have hk : (ENNReal.ofReal (mass (f s))⁻¹)^2 ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hp)).ne'
    have hf : (ENNReal.ofReal (mass (f s))⁻¹)^2 ≠ ⊤ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    rw [← hx]
    exact (ENNReal.mul_le_mul_iff_right hk hf).mp h
  · intro hp d hd f₀ _ hn f hw t ht
    have h := hp d hd f₀ f hw 0 t le_rfl ht
    rwa [hw.initial_value,hn.1,sub_zero,one_mul] at h

/-- Comparison with all times and all masses at the endpoint exponent. -/
theorem question_iff_all_masses : Question ↔ AllMasses := by
  let w : ℕ → ℝ → ℝ≥0∞ := fun _ u => ENNReal.ofReal (Real.exp (-2 * u))
  have hinput : Question ↔ InputBound w := by
    constructor
    · intro h d hd f₀ ha hn f hw t ht
      exact (all_rates_iff_endpoint _ _ ht).mp fun α hα hα' =>
        h d hd f₀ ha hn f hw α hα hα' t ht
    · intro h d hd f₀ ha hn f hw α hα hα' t ht
      exact (all_rates_iff_endpoint _ _ ht).mpr (h d hd f₀ ha hn f hw t ht) α hα hα'
  rw [hinput, profile_iff]
  simp only [PairBound,AllMasses,w,mul_assoc]

/-- Deliberately no reference to the proof of the estimate in either direction. -/
theorem question_iff_original : Question ↔ OriginalStatement := by
  rw [question_iff_all_masses]
  constructor
  · intro h d f f₀ m s t hd hw _ hmass hs hst
    have h' := weak_iff.mpr hw
    have hh := h d hd f₀ f h' s t hs hst
    change mass f₀ = m at hmass
    rw [Dcl_eq (h'.slices _ (hs.trans hst)),Dcl_eq (h'.slices _ hs),hmass,mul_comm] at hh
    exact hh
  · intro h d hd f₀ f hw s t hs hst
    rcases hw.mass_nonneg.eq_or_lt with he | hm
    · rw [(hw.vacuum hd he.symm (hs.trans hst)).2]
      exact zero_le
    rw [Dcl_eq (hw.slices _ (hs.trans hst)),Dcl_eq (hw.slices _ hs),mul_comm]
    exact h hd (weak_iff.mp hw) hm rfl hs hst

/-- The old proof is accepted at the stated type without adapters. -/
theorem original_term : OriginalStatement := @Paper.no_wait

/-- Apply just the transfer to the original theorem. -/
theorem from_original : Question := question_iff_original.mpr original_term

end
end Article
