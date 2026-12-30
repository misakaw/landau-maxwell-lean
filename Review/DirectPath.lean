module
public import SemanticAudit.Verified

@[expose] public section

/- A separate check against the divergence equation in the original coordinates. -/

namespace DirectCheck
open MeasureTheory Set Filter Topology Landau Landau.Velocity
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {f : ℝ → Space d → ℝ} {f₀ : Space d → ℝ}

/-- Pull back the normalized trajectory. Neither the mass nor the matrix
of initial second moments is constrained beyond admissibility and positive mass. -/
theorem version (hd : 2 ≤ d) (hw : Article.Weak f f₀) (hm : 0 < Article.mass f₀) :
    ∃ U G, Article.PositiveVersion f U G ∧ U 0 = f₀ := by
  have hi := (Paper.solution_iff hd).mp (Article.weak_iff.mp hw)
  have h := hi.toSolution.asDensity (by rw [integral_congr_ae hw.initial]; exact hm)
  let m := initialMass (JQHL.positivePart f)
  have hm' : 0 < m := h.positive
  have hk := inv_pos.mpr hm'
  obtain ⟨P,hg,hs⟩ := h.normalize
  obtain ⟨U,G,hU,hG,hder,he⟩ := ArticleFlow.normalized_path
    (hg.weakEq.momentFlow hs) (density_ac _)
  let W (t : ℝ) := P.symm.density m⁻¹⁻¹ (U (m*t))
  let H (t : ℝ) := if 0 < t then W t else f₀
  let R (t : ℝ) (x : Space d) :=
    (m⁻¹⁻¹ * P.symm.jac) * (G (m*t) (P.symm.symm.act x) * m)
  have hh (t : ℝ) (ht : 0 < t) : H t = W t := by simp [H,ht]
  have hzero : H 0 = f₀ := by simp [H]
  let F (p : ℝ × Space d) := (m*p.1, P.symm.symm.act p.2)
  have hc : Continuous F :=
    (continuous_const.mul continuous_fst).prodMk (P.symm.symm.continuous.comp continuous_snd)
  have hF : MapsTo F (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun _ hp => ⟨mul_pos hm' hp.1, mem_univ _⟩
  refine ⟨H,R,⟨?_,?_,?_,?_,?_⟩,hzero⟩
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht'
    · rw [hzero]
      exact hw.initial
    rw [hh t ht']
    obtain ⟨hρ,hmeasure⟩ := he (m*t) (mul_pos hm' ht')
    rw [P.path_density hk, Similarity.path, inv_mul_cancel_left₀ hm'.ne'] at hmeasure
    have valid := P.symm.density_valid (inv_pos.mpr hk) hρ
    have he' : densityMeasure (JQHL.positivePart f t) = densityMeasure (W t) := by
      unfold W
      rw [P.symm.density_image (inv_pos.mpr hk), ← hmeasure, P.image_symm hk]
      rfl
    exact (hi.slices t ht'.le).ae.symm.trans
      (((h.slices t ht'.le).canonical_ae rfl).symm.trans (valid.canonical_ae he'))
  · intro t ht
    rw [hh t ht]
    exact contDiff_const.mul (((hU 0).smooth (m*t) (mul_pos hm' ht)).comp P.symm.symm.smooth)
  · have hc' := (hU 0).2.comp hc.continuousOn hF
    apply (continuousOn_const (c := m⁻¹⁻¹ * P.symm.jac) |>.mul hc').congr
    intro p hp
    exact congrFun (hh p.1 hp.1) p.2
  · exact continuousOn_const.mul ((hG.comp hc.continuousOn hF).mul continuousOn_const)
  · intro t ht x
    have hv : HasDerivAt (fun s : ℝ => m*s) m t := by
      simpa using (hasDerivAt_id' t).const_mul m
    have hv' := ((hder (m*t) (mul_pos hm' ht) (P.symm.symm.act x)).comp t hv).const_mul
      (m⁻¹⁻¹ * P.symm.jac)
    apply hv'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs'
    exact congrFun (hh s hs') x

/-- One classical path for all positive times, with a prescribed initial
density. Uniqueness at positive times is pointwise in velocity. -/
theorem correspondence (hd : 2 ≤ d) (ha : Article.Admissible f₀)
    (hm : 0 < Article.mass f₀) :
    ∃ U G, Article.TabaryCauchy U G f₀ ∧ U 0 = f₀ ∧
      (∀ t : ℝ, 0 < t → ContDiff ℝ ∞ (U t) ∧ (∀ x, 0 < U t x) ∧
        Article.TabaryD (U t) ≠ ⊤ ∧ Article.TabaryD (U t) = Article.Dcl (U t)) ∧
      (∀ f g, Article.TabaryCauchy f g f₀ → ∀ t : ℝ, 0 < t → f t = U t) ∧
      (∀ f, Article.Weak f f₀ ↔
        AEMeasurable (fun p : ℝ × Space d => f p.1 p.2)
          (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set (Space d)))) ∧
          ∀ t : ℝ, 0 ≤ t → f t =ᵐ[volume] U t) := by
  obtain ⟨u,hw,_⟩ := Article.well_posed_from_flow hd ha
  obtain ⟨U,G,hv,h₀⟩ := version hd hw hm
  have hp := hv.tabary hw hd hm
  have hU := hp.weak hd
  refine ⟨U,G,hp,h₀,fun t ht => ⟨hv.space t ht,hp.pointwise hd hm ht⟩,
    ?_,fun _ => hU.same_class hd⟩
  intro F G' hF t ht
  have he := ((hU.same_class hd).mp (hF.weak hd)).2 t ht.le
  exact (Continuous.ae_eq_iff_eq volume (hF.space t ht).continuous
    (hv.space t ht).continuous).mp he

/-- A given weak solution is represented *simultaneously* at every
positive time, with the log-product integral equal to the closed production. -/
theorem same (hd : 2 ≤ d) (hw : Article.Weak f f₀) (hm : 0 < Article.mass f₀) :
    ∃ U G, Article.TabaryCauchy U G f₀ ∧ U 0 = f₀ ∧
      (∀ t, 0 ≤ t → f t =ᵐ[volume] U t) ∧
      ∀ t, 0 < t → Article.TabaryD (U t) = Paper.production (f t) := by
  obtain ⟨U,G,hp,h₀,hval,_,he⟩ := correspondence hd hw.input hm
  have heq := ((he f).mp hw).2
  refine ⟨U,G,hp,h₀,heq,?_⟩
  intro t ht
  rw [(hval _ ht).2.2.2,
    Article.Dcl_congr (hp.slices t ht.le) (hw.slices t ht.le) (heq t ht.le).symm,
    Article.Dcl_eq (hw.slices t ht.le)]

#print axioms version
#print axioms correspondence
#print axioms same

end
end DirectCheck
