module

public import SemanticAudit.Approximate
public import SemanticAudit.SmoothTarget
public import SemanticAudit.Realization

@[expose] public section

/-! The transfer from smooth to arbitrary data is a limiting argument
at each fixed time, with no initial-time differentiability assumption. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {s t m : ℝ}

theorem classical_of_question (h : Question) : ClassicalQuestion := by
  intro d hd f₀ ha hn f hw α hα hα' t ht h₀ p₀ k p hr₀ hr
  rw [Represents.value hd (hw.slices t ht) hr, Represents.value hd ha hr₀]
  exact h d hd f₀ ha hn f hw α hα hα' t ht

theorem classical_iff_tabary : ClassicalQuestion ↔ TabaryQuestion := by
  constructor
  · intro q d hd f₀ ha hn f hw α hα hα' t ht h₀ p₀ h p hr₀ hr
    rw [hr₀.2.tabary,hr.2.tabary]
    exact q d hd f₀ ha hn f hw α hα hα' t ht h₀ p₀ h p hr₀ hr
  · intro q d hd f₀ ha hn f hw α hα hα' t ht h₀ p₀ h p hr₀ hr
    rw [← hr₀.2.tabary,← hr.2.tabary]
    exact q d hd f₀ ha hn f hw α hα hα' t ht h₀ p₀ h p hr₀ hr

theorem smooth_of_tabary (q : TabaryQuestion) : SmoothQuestion := by
  intro d hd f ha hn hw hr α hα hα' t ht
  have hs (u : ℝ) (hu : 0 ≤ u) := ClassicalScore.smooth_score (hr u hu).2.1 (hr u hu).1
  exact q d hd (f 0) ha hn f hw α hα hα' t ht _ _ _ _ ⟨.rfl,hs 0 le_rfl⟩ ⟨.rfl,hs t ht⟩

/-- The nontrivial reverse direction. The same sequence of classical data
works for both endpoints, so the multiplier is unchanged in the limit. -/
theorem question_of_smooth (q : SmoothQuestion) : Question := by
  intro d hd f₀ _ hn f hw α hα hα' t ht
  obtain ⟨g,hg,hlim⟩ := hw.approximate hd hn
  have he (n : ℕ) (u : ℝ) (hu : 0 ≤ u) : TabaryD (g n u) = Dcl (g n u) := by
    obtain ⟨hs,hp,_⟩ := (hg n).2.2 u hu
    exact tabary_direct hd ((hg n).1.slices u hu) hp (ClassicalScore.smooth_score hp hs).logDiff
  have hr (n : ℕ) : RegularPath (g n) := by
    intro u hu
    rw [he n u hu]
    exact (hg n).2.2 u hu
  have hzero := hlim 0 le_rfl
  rw [hw.initial_value] at hzero
  have hmul := ENNReal.Tendsto.mul hzero (.inr ENNReal.ofReal_ne_top)
    (tendsto_const_nhds (x := ENNReal.ofReal (Real.exp (-α*t))))
    (.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  refine le_of_tendsto_of_tendsto' (hlim t ht) hmul ?_
  intro n
  have h := q d hd (g n) (hg n).1.input (hg n).2.1 (hg n).1 (hr n) α hα hα' t ht
  rwa [he n t ht,he n 0 le_rfl] at h

theorem question_iff_smooth : Question ↔ SmoothQuestion :=
  ⟨fun h => smooth_of_tabary (classical_iff_tabary.mp (classical_of_question h)),
    question_of_smooth⟩

theorem question_iff_classical : Question ↔ ClassicalQuestion :=
  ⟨classical_of_question,
    fun h => question_of_smooth (smooth_of_tabary (classical_iff_tabary.mp h))⟩

theorem question_iff_tabary : Question ↔ TabaryQuestion :=
  question_iff_classical.trans classical_iff_tabary

/-- Pointwise identification on all times used by the estimate, including zero. -/
theorem smooth_iff_smooth_pde : SmoothQuestion ↔ SmoothPDEQuestion := by
  constructor
  · intro q d hd f g ha hn hp hr
    exact q d hd f ha hn (hp.weak hd) hr
  intro q d hd f ha hn hw hr α hα hα' t ht
  obtain ⟨u,v,hp,h₀,hs,he⟩ := hw.tabary_version hd hn
  have hEq (a : ℝ) (h : 0 ≤ a) : u a = f a := by
    rcases h.eq_or_lt with rfl | h'
    · exact h₀
    exact (Continuous.ae_eq_iff_eq volume (hs _ h').continuous (hr _ h'.le).1.continuous).mp
      (he a h'.le).symm
  have hu : RegularPath u := by
    intro a h
    rw [hEq a h]
    exact hr a h
  have hh := q d hd u v (h₀.symm ▸ ha) (h₀.symm ▸ hn) (h₀.symm ▸ hp) hu α hα hα' t ht
  rwa [hEq t ht, h₀] at hh

theorem question_iff_smooth_pde : Question ↔ SmoothPDEQuestion :=
  question_iff_smooth.trans smooth_iff_smooth_pde

end
end Article
