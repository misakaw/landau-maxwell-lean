module

public import SemanticAudit.Reverse
public import SemanticAudit.Direct

@[expose] public section

/-! Tests for a change of exponent, normalization, factor, or time origin. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {m s t : ℝ}

/-- Re-derive Paper.optimal_factor, including the prescribed mass of the
witness. Audit.lean compares the entire type to the original declaration. -/
theorem original_optimal_factor (hd : 2 ≤ d) (hm : 0 < m) (hs : 0 ≤ s) (hst : s < t)
    {c : ℝ} (hc : c < Real.exp (-2*m*(t-s))) :
    ∃ f : ℝ → Paper.V d → ℝ, Paper.Solution f (f 0) ∧ (∫ v, f 0 v) = m ∧
      (∀ u, 0 ≤ u → ContDiff ℝ ∞ (f u) ∧ (∀ v, 0 < f u v) ∧
        (∀ x y, Paper.radiusSq x = Paper.radiusSq y → f u x = f u y) ∧
        Paper.production (f u) ≠ ⊤) ∧
      0 < Paper.production (f s) ∧ ENNReal.ofReal c * Paper.production (f s) <
        Paper.production (f t) := by
  obtain ⟨f,h,hr,he,hp,hv⟩ := Velocity.sharp_interval_jqhl hd hm hs hst hc
  have hf := (Paper.solution_iff hd).mpr h
  refine ⟨f,hf,he,fun u hu => ⟨hr.smooth u hu,hr.pos u hu,hr.radial u hu,?_⟩,?_,?_⟩
  · rw [Paper.production_eq (hf.slices _ hu)]
    exact hr.finite u hu
  · rw [Paper.production_eq (hf.slices _ hs)]
    exact hp
  rw [Paper.production_eq (hf.slices _ hs),Paper.production_eq (hf.slices _ (hs.trans hst.le))]
  exact hv

/-- The rate cannot be used unchanged across masses. In particular one
can take m = 1/2 and α = 3/2, which lies strictly between 0 and 2. -/
theorem mass_counterexample (hd : 2 ≤ d) (hm : 0 < m) (ht : 0 < t)
    {α : ℝ} (hα : 2*m < α) :
    ∃ f : ℝ → V d → ℝ, Weak f (f 0) ∧ mass (f 0) = m ∧
      (∀ u : ℝ, 0 ≤ u → ContDiff ℝ ∞ (f u) ∧ (∀ x, 0 < f u x) ∧
        TabaryD (f u) = Dcl (f u) ∧ TabaryD (f u) ≠ ⊤) ∧
      0 < TabaryD (f 0) ∧
        TabaryD (f 0) * ENNReal.ofReal (Real.exp (-α*t)) < TabaryD (f t) := by
  have hc : Real.exp (-α*t) < Real.exp (-2*m*(t-0)) := by
    rw [sub_zero,neg_mul 2 m]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hα) ht)
  obtain ⟨f,h,he,hr,hp,hv⟩ := original_optimal_factor hd hm le_rfl ht hc
  have hw := weak_iff.mpr h
  have heq (u : ℝ) (hu : 0 ≤ u) : TabaryD (f u) = Dcl (f u) :=
    tabary_direct hd (hw.slices _ hu) (hr u hu).2.1
      (ClassicalScore.smooth_score (hr u hu).2.1 (hr u hu).1).logDiff
  have heq' (u : ℝ) (hu : 0 ≤ u) : TabaryD (f u) = Paper.production (f u) :=
    (heq u hu).trans (Dcl_eq (hw.slices _ hu))
  refine ⟨f,hw,he,fun u hu => ⟨(hr u hu).1,(hr u hu).2.1,heq u hu,?_⟩,?_,?_⟩
  · rw [heq' u hu]
    exact (hr u hu).2.2.2
  · rw [heq' 0 le_rfl]
    exact hp
  rw [heq' 0 le_rfl,heq' t ht.le,mul_comm]
  exact hv

/-- Full classification of uniform multipliers. Even at time zero the
coefficient cannot be smaller than one. -/
theorem inputBound_iff (w : ℕ → ℝ → ℝ≥0∞) :
    InputBound w ↔ ∀ d : ℕ, 2 ≤ d → ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (Real.exp (-2*t)) ≤ w d t := by
  constructor
  · intro h d hd t ht
    rcases ht.eq_or_lt with rfl | ht'
    · obtain ⟨h₀,f,ha,hn,hw,hp,hf,_⟩ :=
        sharp_normalized_example hd (t := 1) zero_lt_one (Real.exp_pos _)
      have hz := h d hd h₀ ha hn f hw 0 le_rfl
      rw [hw.initial_value] at hz
      rw [mul_zero,Real.exp_zero,ENNReal.ofReal_one]
      exact (ENNReal.mul_le_mul_iff_right hp.ne' hf).mp (by rwa [mul_one])
    by_contra! hlt
    have hf : w d t ≠ ⊤ := (lt_top_of_lt hlt).ne
    have hc := hlt
    rw [← ENNReal.ofReal_toReal hf] at hc
    obtain ⟨h₀,f,ha,hn,hw,_,_,hb,_⟩ := sharp_normalized_example hd ht'
      ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hc)
    rw [ENNReal.ofReal_toReal hf,mul_comm] at hb
    exact hb.not_ge (h d hd h₀ ha hn f hw t ht)
  · intro h d hd f₀ _ hn f hw t ht
    exact (hw.unit_rate hd hn.1 (le_refl 2) ht).trans (mul_le_mul_right (h d hd t ht) _)

end
end Article
