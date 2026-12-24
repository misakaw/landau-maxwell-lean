module

public import SemanticAudit.MixScore
public import SemanticAudit.Moving
public import SemanticAudit.Identification

@[expose] public section

/-! Positive-time finiteness directly from the Gaussian convolution.
No estimate for the decay of the production is used. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d : ℕ} {μ : Measure (Space d)} {ν : Curve d} {f : ℝ → Space d → ℝ}
  {r s t : ℝ}

/-- The two square-integrability assertions give a finite distributional cost. -/
theorem finite_mix_of_scores [IsProbabilityMeasure μ] (hd : 2 ≤ d) (h : SecondMoments μ)
    (r : ℝ) (hs : 0 < s)
    (hb : (∀ i, MemLp (D i (logMix μ r s)) 2 (law (logMix μ r s))) ∧
      ∀ i j, MemLp (rot i j (logMix μ r s)) 2 (law (logMix μ r s))) :
    closedD (mix μ r s) ≠ ⊤ := by
  let k := mix μ r s
  let p : Space d → Space d := fun x i => D i (logMix μ r s) x
  have hc : Article.ClassicalScore k p := by
    have hp := Article.ClassicalScore.smooth_score
      (fun x => mix_pos x r μ hs) (smooth_mix r μ hs)
    simp only [Article.partial_eq] at hp
    exact hp
  have he : densityMeasure k = law (logMix μ r s) := by
    unfold k
    rw [← densityOf_logMix r hs]
    rfl
  have h₂ : SecondMoments (densityMeasure k) := he.symm ▸ h.mixed_moments r hs
  have hi : ∀ c, MemLp (fieldComponent p c) 2 (densityMeasure k) := by
    rw [he]
    rintro (i|⟨i,j⟩)
    · exact hb.1 i
    · exact hb.2 i j
  have hk : Density k := density_mix r hs
  let _ := hk.finite
  have hm := Article.root_mem hk hc.measurable hi
  have hf : closedF k ≠ ⊤ := by
    rw [(hc.weak_gradient hm).closedF_eq]
    exact ENNReal.mul_ne_top (by norm_num) (finite_cost hd h₂ hm)
  exact ne_top_of_le_ne_top hf tsub_le_self

theorem finite_mix_path (h : MomentFlow ν) (hac : ν 0 ≪ volume) (ht : 0 < t) :
    ∃ ρ, Density ρ ∧ ν t = densityMeasure ρ ∧ closedD ρ ≠ ⊤ := by
  obtain ⟨κ,hk⟩ := reserve_exists h.dim (h.normal 0 le_rfl) hac
  obtain ⟨ξ,hξ,he⟩ := residual_solution h.dim (h.normal 0 le_rfl) hk
  let _ := hξ.prob t ht.le
  have hp := lost_pos hk.pos ht
  exact ⟨_,density_mix _ hp,remove_auxiliary h hk hξ he ht (fun _ _ hrs => moves h hk hξ hrs),
    finite_mix_of_scores h.dim (hξ.second t ht.le) _ hp
      (mix_score (hξ.second t ht.le) _ hp)⟩


/-- Both the normalization and its inverse preserve finiteness. -/
theorem finite_flow (h : DensitySolution f) (ht : 0 < t) :
    closedD (f t) ≠ ⊤ := by
  have hm : 0 < initialMass f := h.positive
  obtain ⟨P,hg,hs⟩ := h.normalize
  have hp := mul_pos hm ht
  obtain ⟨ρ,hρ,he,hf⟩ :=
    finite_mix_path (hg.weakEq.momentFlow hs) (density_ac _) hp
  have ha := ((hg.slices _ hp.le).canonical_ae rfl).symm.trans (hρ.canonical_ae he)
  have hb := (closedD_congr ha).trans_ne hf
  rw [h.at_scaled_time P ht.le] at hb
  intro htop
  have hk : (ENNReal.ofReal (initialMass f)⁻¹)^2 ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne'
  exact hb (by rw [htop,ENNReal.mul_top hk])

end
end Landau.Velocity.ArticleFlow

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {s t m : ℝ}

/-- Positive-time finiteness follows from the Gaussian variance already in
the solution, separately from any rate or monotonicity estimate. -/
theorem Weak.finite_by_smoothing (hw : Weak f f₀) (hd : 2 ≤ d) (ht : 0 < t) :
    Dcl (f t) ≠ ⊤ := by
  rcases hw.mass_nonneg.eq_or_lt with hz | hp
  · rw [(hw.vacuum hd hz.symm ht.le).2]
    exact ENNReal.zero_ne_top
  have hi := (Paper.solution_iff hd).mp (weak_iff.mp hw)
  have hden := hi.toSolution.asDensity (by rw [integral_congr_ae hw.initial]; exact hp)
  rw [Dcl_eq_closed (hw.slices _ ht.le),← Velocity.closedD_congr (hi.slices t ht.le).ae]
  exact Velocity.ArticleFlow.finite_flow hden ht

end
end Article
