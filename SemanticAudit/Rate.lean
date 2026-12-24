module

public import SemanticAudit.Interfaces
public import SemanticAudit.Examples
public import SemanticAudit.Trace

@[expose] public section

/-! Rate, endpoints and counterexamples to any uniformly stronger exponent. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- Exact quantifier check: all rates below two already imply the endpoint
by taking a limit. This works when the initial value is infinite as well. -/
theorem all_rates_iff_endpoint (A B : ℝ≥0∞) (ht : 0 ≤ t) :
    (∀ α : ℝ, 0 < α → α < 2 → B ≤ A * ENNReal.ofReal (Real.exp (-α*t))) ↔
      B ≤ A * ENNReal.ofReal (Real.exp (-2*t)) := by
  constructor
  · intro h
    have hcont : Continuous (fun α : ℝ => Real.exp (-α*t)) := by fun_prop
    have hl := ENNReal.tendsto_ofReal
      ((hcont.tendsto 2).mono_left (nhdsWithin_le_nhds : 𝓝[<] (2:ℝ) ≤ 𝓝 _))
    have hpos := ENNReal.ofReal_pos.mpr (Real.exp_pos (-2*t))
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.Tendsto.const_mul (a := A) hl (Or.inl hpos.ne'))
    have ha : ∀ᶠ α : ℝ in 𝓝[<] 2, 0 < α :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 2))
    filter_upwards [ha,self_mem_nhdsWithin] with α hα hα'
    exact h α hα hα'
  · intro h α _ hα
    exact h.trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hα.le) ht))) _)

/-- Expose exactly what occurs in the original Lean theorem, now also at mass zero. -/
theorem original_all_masses (hd : 2 ≤ d) (hw : Paper.Solution f f₀)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Paper.production (f t) ≤ ENNReal.ofReal (Real.exp (-2 * (∫ v, f₀ v) * (t-s))) *
      Paper.production (f s) := by
  have h := weak_iff.mpr hw
  have he := all_masses d hd f₀ f h s t hs hst
  rw [Dcl_eq (h.slices _ (hs.trans hst)), Dcl_eq (h.slices _ hs), mul_comm (Paper.production _)] at he
  exact he

/-- The monotonicity from Theorem 1.1 of Jiang et al. -/
theorem Weak.monotone (hw : Weak f f₀) (hd : 2 ≤ d) (hs : 0 ≤ s) (hst : s ≤ t) :
    Dcl (f t) ≤ Dcl (f s) := by
  apply (all_masses _ hd _ _ hw _ _ hs hst).trans
  apply mul_le_of_le_one_right zero_le
  apply ENNReal.ofReal_le_one.mpr
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hw.mass_nonneg) (sub_nonneg.mpr hst))

/-- A negative control: a mistaken rate above two fails on a smooth, positive,
fully normalized input, for every dimension and every positive observation time. -/
theorem counterexample (hd : 2 ≤ d) (ht : 0 < t) {α : ℝ} (hα : 2 < α) :
    ∃ f₀ : V d → ℝ, ∃ f, Admissible f₀ ∧ Normalized f₀ ∧ Weak f f₀ ∧
      ContDiff ℝ ∞ f₀ ∧ (∀ x, 0 < f₀ x) ∧ 0 < Dcl f₀ ∧ Dcl f₀ ≠ ⊤ ∧
      Dcl (f t) ≠ ⊤ ∧ Dcl f₀ * ENNReal.ofReal (Real.exp (-α*t)) < Dcl (f t) := by
  have hlt := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hα) ht)
  obtain ⟨h,f,ha,hn,hw,hpos,hfin,hbad,hft,hs,hp⟩ := sharp_normalized_example hd ht hlt
  exact ⟨h,f,ha,hn,hw,hs,hp,hpos,hfin,hft,by rw [mul_comm]; exact hbad⟩

end
end Article
