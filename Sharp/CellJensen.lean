module
public import Sharp.Transition

@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem cell_range (P : Measure ℝ) [IsProbabilityMeasure P] (f : ℝ → ℝ)
    (hm : Measurable f) {L : ℝ} (hpos : ∀ x, 0 < f x) (hb : ∀ x, f x ≤ L) :
    (∫ x, f x ∂P) ∈ Ioc (0:ℝ) L := by
  have hL : 0 < L := (hpos 0).trans_le (hb 0)
  have hfint : Integrable f P := by
    refine (integrable_const L).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (hpos x)]
    exact hb x
  have hposInt : 0 < ∫ x, f x ∂P := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hfint).2
    rw [show Function.support f = Set.univ by
      ext x
      simp [Function.mem_support, (hpos x).ne']]
    simp
  have hle : (∫ x, f x ∂P) ≤ L := by
    calc
      (∫ x, f x ∂P) ≤ ∫ x, (fun _ : ℝ => L) x ∂P :=
        integral_mono_ae hfint (integrable_const L) (ae_of_all P hb)
      _ = L := by simp
  exact ⟨hposInt, hle⟩

theorem cell_jensen (P : Measure ℝ) [IsProbabilityMeasure P] (f : ℝ → ℝ)
    (hm : Measurable f) {L : ℝ} (hpos : ∀ x, 0 < f x) (hb : ∀ x, f x ≤ L) :
    (∫ x, f x ∂P)*Real.log (∫ x, f x ∂P) ≤ ∫ x, f x * Real.log (f x) ∂P := by
  let m := ∫ x, f x ∂P
  have hmrange : m ∈ Ioc (0:ℝ) L := cell_range P f hm hpos hb
  have hmpos : 0 < m := hmrange.1
  have hL : 0 < L := (hpos 0).trans_le (hb 0)
  have hfint : Integrable f P := by
    refine (integrable_const L).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (hpos x)]
    exact hb x
  let g := fun x : ℝ => f x * Real.log (f x)
  have hgmeas : Measurable g := by
    dsimp [g]
    exact Real.continuous_mul_log.measurable.comp hm
  have hcont : ContinuousOn (fun x : ℝ => x*Real.log x) (Icc (0:ℝ) L) :=
    Real.continuous_mul_log.continuousOn
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hgint : Integrable g P := by
    refine (integrable_const B).mono' hgmeas.aestronglyMeasurable ?_
    filter_upwards with x
    have hmem : f x ∈ Icc (0:ℝ) L := ⟨(hpos x).le, hb x⟩
    have hbound := hC (f x) hmem
    dsimp [g,B]
    exact le_trans hbound (le_max_left _ _)
  have hpoint (x : ℝ) : m*Real.log m ≤ g x-(Real.log m+1)*(f x-m) := by
    have hz : 0 ≤ f x/m := div_nonneg (hpos x).le hmpos.le
    have h := Real.self_sub_one_le_mul_log hz
    have hlog : Real.log (f x/m) = Real.log (f x)-Real.log m :=
      Real.log_div (hpos x).ne' hmpos.ne'
    rw [hlog] at h
    have hmul := mul_le_mul_of_nonneg_left h hmpos.le
    dsimp [g]
    field_simp [hmpos.ne'] at hmul
    nlinarith [hmul]
  have hrightInt : Integrable (fun x => g x-(Real.log m+1)*(f x-m)) P := by
    exact hgint.sub ((hfint.sub (integrable_const m)).const_mul (Real.log m+1))
  let k := fun x : ℝ => (Real.log m+1)*(f x-m)
  have hkint : Integrable k P := (hfint.sub (integrable_const m)).const_mul (Real.log m+1)
  have hmono := integral_mono_ae (integrable_const (m*Real.log m)) hrightInt
    (ae_of_all P hpoint)
  have hEval : ∫ x, g x-(Real.log m+1)*(f x-m) ∂P = ∫ x, g x ∂P := by
    change (∫ x, (g-k) x ∂P) = _
    rw [integral_sub' hgint hkint, integral_const_mul]
    change (∫ x, g x ∂P) - (Real.log m+1)*(∫ x, f x-m ∂P) = _
    rw [integral_sub hfint (integrable_const m)]
    simp [m]
  have hleft : ∫ x, (fun _ : ℝ => m*Real.log m) x ∂P = m*Real.log m := by simp
  rw [hleft,hEval] at hmono
  simpa [m,g] using hmono

end
end Landau.Sharp
