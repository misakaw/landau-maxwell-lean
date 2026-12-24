module

public import SemanticAudit.NormalizedPath
public import SemanticAudit.Changes
public import SemanticAudit.FromPDE
public import SemanticAudit.FluxIntegrable

@[expose] public section

/-! Every normalized weak solution has a genuine classical PDE representative and conversely. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {u v : ℝ → V d → ℝ}

/-- No current integrability at any time is posited for the weak solution.
Finite positive-time production and smoothness give this for its version. -/
theorem PositiveVersion.tabary (hv : PositiveVersion f u v) (hw : Weak f f₀)
    (hd : 2 ≤ d) (hm : 0 < mass f₀) : TabaryCauchy u v f₀ := by
  have ha (t : ℝ) (ht : 0 < t) := (hw.slices t ht.le).congr (hv.same _ ht.le)
  have hp := hv.cauchy_of_coefficients hw hd fun t ht => coefficients hd (ha t ht)
  have hi (t : ℝ) (ht : 0 < t) := (hp.weak hd).direct_value hd hm ht (hv.space t ht).continuous
  have hflux (t : ℝ) (ht : 0 < t) (i : Fin d) (x : V d) :
      Integrable (currentTerm (u t) i x) :=
    current_integrable hd (ha t ht) (hi t ht).1 (hv.space t ht)
      ((hp.weak hd).finite_by_smoothing hd ht) i x
  refine ⟨hp.initial,hp.slices,hp.energy_bound,hp.trace,hp.space,hp.value_cont,hp.rate_cont,
    hp.rate,hflux,?_⟩
  intro t ht x
  rw [landauOp_eq hd (ha t ht) ((hp.space t ht).of_le (by norm_num)) (hflux t ht)]
  exact hp.pde t ht x

theorem Weak.tabary_version (hw : Weak f f₀) (hd : 2 ≤ d) (hn : Normalized f₀) :
    ∃ U G, TabaryCauchy U G f₀ ∧ U 0 = f₀ ∧ (∀ t, 0 < t → ContDiff ℝ ∞ (U t)) ∧
      ∀ t, 0 ≤ t → f t =ᵐ[volume] U t := by
  obtain ⟨U,G,hv,h₀⟩ := hw.positive_version hd hn
  exact ⟨U,G,hv.tabary hw hd (hn.1.symm ▸ zero_lt_one),h₀,hv.space,hv.same⟩

/-- Existence, uniqueness and the complete class of representatives. -/
theorem same_solutions : SameSolutions := by
  intro d hd f₀ ha hn
  obtain ⟨f,hw,_⟩ := well_posed_from_flow hd ha
  obtain ⟨U,G,hp,h₀,hs,_⟩ := hw.tabary_version hd hn
  have hwU := hp.weak hd
  refine ⟨U,G,hp,h₀,fun t ht =>
    ⟨hs t ht,hp.pointwise hd (hn.1.symm ▸ zero_lt_one) ht⟩,?_,fun _ => hwU.same_class hd⟩
  intro F G' hp' t ht
  have he := ((hwU.same_class hd).mp (hp'.weak hd)).2 t ht.le
  exact (Continuous.ae_eq_iff_eq volume (hp'.space t ht).continuous (hs t ht).continuous).mp he

/-- The two logical directions explicitly transfer inequality and initial datum.
This proof never calls the no-wait estimate being compared. -/
theorem question_iff_pde : Question ↔ DirectPDEQuestion := by
  constructor
  · intro hq d hd f₀ ha hn f g hp α hα hα' t ht
    obtain ⟨hpos,hfin,he⟩ := hp.pointwise hd (hn.1.symm ▸ zero_lt_one) ht
    refine ⟨hpos,hfin,?_⟩
    rw [he]
    exact hq d hd f₀ ha hn f (hp.weak hd) α hα hα' t ht.le
  · intro hq d hd f₀ ha hn f hw α hα hα' t ht
    rcases ht.eq_or_lt with rfl | ht'
    · exact (hw.at_zero α).le
    obtain ⟨U,G,hp,_,_,he⟩ := hw.tabary_version hd hn
    have heq := Dcl_congr (hw.slices t ht) (hp.slices t ht) (he t ht)
    rw [heq, ← (hp.pointwise hd (hn.1.symm ▸ zero_lt_one) ht').2.2]
    exact (hq d hd f₀ ha hn U G hp α hα hα' t ht').2.2

theorem pde_answer : DirectPDEQuestion := question_iff_pde.mp answer

theorem correspondence : Correspondence :=
  ⟨same_solutions,pde_answer,question_iff_pde,question_iff_tabary_mixed,question_iff_mixed⟩

end
end Article
