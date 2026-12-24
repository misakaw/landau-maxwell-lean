module

public import SemanticAudit.Tests
public import Mathlib.Topology.Algebra.Support

@[expose] public section

/-! Relate compactly supported smooth tests on `(0, ∞)` to zero-extended tests. -/

namespace Article
open Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false

/-- Smoothness on the open half-line, with the support of the restriction contained
in a compact subset of that half-line. -/
def OpenTimeTest (η : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ η (Ioi 0) ∧
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioi 0 ∧
      ((Subtype.val : Ioi (0 : ℝ) → ℝ) ''
        Function.support (fun t : Ioi (0 : ℝ) => η t)) ⊆ K

/-- Extend an open-half-line test by zero to nonpositive times. -/
def zeroExtend (η : ℝ → ℝ) (t : ℝ) : ℝ := if 0 < t then η t else 0

theorem zeroExtend_of_pos {η : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    zeroExtend η t = η t := by
  simp [zeroExtend, ht]

theorem zeroExtend_deriv_of_pos {η : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    deriv (zeroExtend η) t = deriv η t := by
  have hEq : zeroExtend η =ᶠ[𝓝 t] η := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact zeroExtend_of_pos hx
  exact hEq.deriv_eq

theorem zeroExtend_eq_self_of_timeTest {η : ℝ → ℝ} (hη : TimeTest η) :
    zeroExtend η = η := by
  funext t
  by_cases ht : 0 < t
  · exact zeroExtend_of_pos ht
  · have htη : t ∉ tsupport η := by
      intro hmem
      exact (not_le_of_gt (hη.2.2 hmem)) (le_of_not_gt ht)
    simp [zeroExtend, ht, image_eq_zero_of_notMem_tsupport htη]

private theorem zeroExtend_eq_zero_outside {η : ℝ → ℝ} {K : Set ℝ}
    (hK : ((Subtype.val : Ioi (0 : ℝ) → ℝ) ''
      Function.support (fun t : Ioi (0 : ℝ) => η t)) ⊆ K)
    {t : ℝ} (ht : t ∉ K) : zeroExtend η t = 0 := by
  by_cases hpos : 0 < t
  · have hη : η t = 0 := by
      by_contra hη
      have hmem : (⟨t, hpos⟩ : Ioi (0 : ℝ)) ∈
          Function.support (fun x : Ioi (0 : ℝ) => η x) := by
        change η t ≠ 0
        exact hη
      have himage : t ∈ (Subtype.val : Ioi (0 : ℝ) → ℝ) ''
          Function.support (fun x : Ioi (0 : ℝ) => η x) :=
        ⟨⟨t, hpos⟩, hmem, rfl⟩
      exact ht (hK himage)
    simp [zeroExtend, hpos, hη]
  · simp [zeroExtend, hpos]

private theorem zeroExtend_contDiff {η : ℝ → ℝ} {K : Set ℝ}
    (hη : ContDiffOn ℝ ∞ η (Ioi 0)) (hKcompact : IsCompact K)
    (hKpos : K ⊆ Ioi 0)
    (hKsupport : ((Subtype.val : Ioi (0 : ℝ) → ℝ) ''
      Function.support (fun t : Ioi (0 : ℝ) => η t)) ⊆ K) :
    ContDiff ℝ ∞ (zeroExtend η) := by
  have hKclosed : IsClosed K := hKcompact.isClosed
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases hpos : 0 < t
  · have hnhds : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds hpos
    have hηt : ContDiffAt ℝ ∞ η t := hη.contDiffAt hnhds
    have hEq : zeroExtend η =ᶠ[𝓝 t] η := by
      filter_upwards [hnhds] with x hx
      exact zeroExtend_of_pos hx
    exact hηt.congr_of_eventuallyEq hEq
  · have htK : t ∉ K := by
      intro ht
      have htpos : 0 < t := hKpos ht
      exact (not_le_of_gt htpos) (le_of_not_gt hpos)
    have hEq : zeroExtend η =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hKclosed.compl_mem_nhds htK] with x hx
      exact zeroExtend_eq_zero_outside hKsupport hx
    exact (contDiff_const.contDiffAt).congr_of_eventuallyEq hEq

theorem openTimeTest_zeroExtend {η : ℝ → ℝ} (hη : OpenTimeTest η) :
    TimeTest (zeroExtend η) := by
  obtain ⟨hηsmooth, K, hKcompact, hKpos, hKsupport⟩ := hη
  have hsupport : tsupport (zeroExtend η) ⊆ K := by
    apply closure_minimal
    · intro t ht
      by_contra htK
      have hzero := zeroExtend_eq_zero_outside hKsupport htK
      exact ht hzero
    · exact hKcompact.isClosed
  exact ⟨zeroExtend_contDiff hηsmooth hKcompact hKpos hKsupport,
    hKcompact.of_isClosed_subset (isClosed_tsupport (zeroExtend η)) hsupport,
    hsupport.trans hKpos⟩

theorem timeTest_restrict_open {η : ℝ → ℝ} (hη : TimeTest η) : OpenTimeTest η := by
  refine ⟨hη.1.contDiffOn, tsupport η, hη.2.1, hη.2.2, ?_⟩
  rintro t ⟨x, hx, rfl⟩
  exact subset_tsupport η (by simpa using hx)

private theorem openTimeTest_of_zeroExtend_timeTest {η : ℝ → ℝ}
    (hη : TimeTest (zeroExtend η)) : OpenTimeTest η := by
  refine ⟨?_, tsupport (zeroExtend η), hη.2.1, hη.2.2, ?_⟩
  · apply hη.1.contDiffOn.congr
    intro t ht
    exact (zeroExtend_of_pos ht).symm
  · rintro t ⟨x, hx, rfl⟩
    have hηx : η (x : ℝ) ≠ 0 := by simpa using hx
    have hne : zeroExtend η (x : ℝ) ≠ 0 := by
      simpa only [zeroExtend_of_pos x.property] using hηx
    exact subset_tsupport (zeroExtend η) hne

theorem zeroExtend_timeTest_iff {η : ℝ → ℝ} :
    TimeTest (zeroExtend η) ↔ OpenTimeTest η := by
  constructor
  · intro hη
    exact openTimeTest_of_zeroExtend_timeTest hη
  · exact openTimeTest_zeroExtend

end
end Article
