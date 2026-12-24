module

public import SemanticAudit.PDEBridge
public import SemanticAudit.Independent

@[expose] public section

/-! Uniqueness of the entire class of representatives and comparison of the initial-value conventions. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {u : ℝ → V d → ℝ}

/-- The definition uses the completed product measure. Agreement at each
fixed time is used separately. No uncountable union of exceptional sets is taken. -/
theorem Weak.change_version (hw : Weak f f₀)
    (hj : AEMeasurable (fun p : ℝ × V d => u p.1 p.2)
      (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set (V d)))))
    (he : ∀ t, 0 ≤ t → u t =ᵐ[volume] f t) : Weak u f₀ := by
  have ha (t : ℝ) (ht : 0 ≤ t) := (hw.slices t ht).congr (he t ht).symm
  have hp (t : ℝ) (ht : 0 ≤ t) (φ : V d → ℝ) : pairing (u t) φ = pairing (f t) φ :=
    integral_congr_ae ((he t ht).mul (EventuallyEq.refl _ _))
  refine ⟨(he 0 le_rfl).trans hw.initial,ha,hj,?_,?_,
    fun _ hφ hc _ ht => B_absolute (ha _ ht) hφ hc,?_⟩
  · intro T hT
    obtain ⟨C,hC⟩ := hw.locally_bounded T hT
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have ht' : energy (u t) = energy (f t) :=
      integral_congr_ae ((EventuallyEq.refl _ _).mul (he t ht.1))
    rw [Function.comp_apply,ht']
    exact hC ⟨t,ht,rfl⟩
  · exact fun φ hφ hc => (hw.continuous φ hφ hc).congr fun t ht => hp t ht φ
  · intro φ hφ hc η hη
    have hv : timeIntegrand f φ η =ᵐ[volume.restrict (Ici 0)] timeIntegrand u φ η := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [timeIntegrand,timeIntegrand,hp t ht φ,B_measure (ha t ht),
        B_measure (hw.slices t ht),Velocity.densityMeasure_congr (he t ht)]
    obtain ⟨hi,heq⟩ := hw.equation φ hφ hc η hη
    exact ⟨hi.congr hv,(integral_congr_ae hv).symm.trans heq⟩

theorem Weak.same_class (hw : Weak f f₀) (hd : 2 ≤ d) :
    Weak u f₀ ↔ AEMeasurable (fun p : ℝ × V d => u p.1 p.2)
      (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set (V d)))) ∧
      ∀ t, 0 ≤ t → u t =ᵐ[volume] f t := by
  refine ⟨fun hu => ⟨hu.jointly,?_⟩,fun h => hw.change_version h.1 h.2⟩
  obtain ⟨_,_,huniq⟩ := well_posed_from_flow hd hw.input
  exact fun t ht => (huniq u hu t ht).symm.trans (huniq f hw t ht)

/-- Right at the endpoint the definition of the trace gives equality. -/
theorem Weak.at_zero (hw : Weak f f₀) (α : ℝ) :
    Dcl (f 0) = Dcl f₀ * ENNReal.ofReal (Real.exp (-α * 0)) := by
  simp [hw.initial_value]

/-- Logical comparison by changing representatives, in both directions. -/
theorem question_iff_tabary_mixed : Question ↔ TabaryMixed := by
  constructor
  · intro hq d hd f₀ ha hn f hw α hα hα' t ht
    obtain ⟨h,he,hs,hp⟩ := hw.smooth_slice hd (hn.1.symm ▸ zero_lt_one) ht
    refine ⟨⟨h,_,he,ClassicalScore.smooth_score hp hs⟩,?_⟩
    intro k p hr
    rw [Represents.tabary_value hd (hw.slices _ ht.le) hr]
    exact ⟨hw.finite_by_smoothing hd ht,hq d hd f₀ ha hn f hw α hα hα' t ht.le⟩
  · intro hq d hd f₀ ha hn f hw α hα hα' t ht
    rcases ht.eq_or_lt with rfl | ht'
    · exact (hw.at_zero α).le
    obtain ⟨⟨k,p,hr⟩,hφ⟩ := hq d hd f₀ ha hn f hw α hα hα' t ht'
    rw [← Represents.tabary_value hd (hw.slices _ ht) hr]
    exact (hφ k p hr).2

theorem question_iff_mixed : Question ↔ MixedQuestion := by
  rw [question_iff_tabary_mixed]
  constructor
  · intro hq d hd f₀ ha hn f hw α hα hα' t ht
    obtain ⟨hex,hv⟩ := hq d hd f₀ ha hn f hw α hα hα' t ht
    refine ⟨hex,?_⟩
    intro h p hr
    rw [← hr.2.tabary]
    exact (hv h p hr).2
  · intro hq d hd f₀ ha hn f hw α hα hα' t ht
    obtain ⟨hex,hv⟩ := hq d hd f₀ ha hn f hw α hα hα' t ht
    refine ⟨hex,?_⟩
    intro h p hr
    constructor
    · rw [Represents.tabary_value hd (hw.slices _ ht.le) hr]
      exact hw.finite_by_smoothing hd ht
    · rw [hr.2.tabary]
      exact hv h p hr

end
end Article
