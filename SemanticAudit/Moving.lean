module

public import SemanticAudit.Decay
public import SemanticAudit.Shift
public import SemanticAudit.Diagonal
public import SemanticAudit.Variance

@[expose] public section

/-! Every positive-time slice admits a strictly positive smooth representative. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {ν : Curve d} {M : ℝ → Fin d → ℝ}
  {μ : Measure (Space d)} {φ : Space d → ℝ} {x : Space d} {r s t b C : ℝ}

variable {κ : ℝ} {ξ : Curve d} {f : ℝ → Space d → ℝ}

/-- The variance only has to be positive at strictly positive times. -/
theorem moves_positive (h : MomentFlow ν) (hk : Reserve (ν 0) κ)
    (hξ : LinearLaw (residual (ν 0) κ) ξ) (hr : 0 < r)
    (hs : ∀ t, 0 < t → 0 < spread κ r s t) :
    Evolves (flowCoeff ν r s) (shifted ξ κ r s) := by
  intro x t ht
  let R := r * shrink κ
  let V := spread κ r s
  let F (u v : ℝ) := mix (ξ u) R (V v) x
  let G (u v : ℝ) := speed κ r v * ((1/2 : ℝ) * ∑ i, D i (D i (mix (ξ u) R (V v))) x)
  have hv (v : ℝ) (hp : 0 < v) : 0 < V v := hs v hp
  have h1 := fixed_smoothing hξ (residual_cont _ _)
    (fun _ hu => residual_allowed h.dim (h.normal 0 le_rfl) hk hu)
    (mul_pos hr (shrink_pos hk)) (hv t ht) ht x
  have h2 (u : ℝ) (hu : 0 < u) (v : ℝ) (hv' : 0 < v) :
      HasDerivAt (F u) (G u v) v := by
    let _ := hξ.prob u hu.le
    have hheat := (variance_deriv (ξ u) R x (hv v hv')).comp v (spread_deriv κ r s v)
    exact hheat.congr_deriv (mul_comm _ _)
  have hc : ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) (t,t) := by
    have hs : Continuous (fun p : ℝ × ℝ => speed κ r p.2) := by unfold speed; fun_prop
    have hfst : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (t,t)) (𝓝 t) := continuous_fst.tendsto _
    have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,t), 0 ≤ p.1 :=
      (hfst.eventually (lt_mem_nhds ht)).mono fun _ hu => le_of_lt hu
    refine hs.continuousAt.mul (continuousAt_const.mul ?_)
    apply tendsto_finsetSum
    intro i _
    exact second_converges hξ i R x ht.le hfst hp (hv t ht)
      ((spread_deriv κ r s t).continuousAt.tendsto.comp (continuous_snd.tendsto (t,t)))
  have hder := diagonal_derivative (F := F) (G := G) ht h1 h2 hc
  exact hder.congr_deriv (generator_sum (effective h hk ht.le r s) _ x)

theorem moves (h : MomentFlow ν) (hk : Reserve (ν 0) κ)
    (hξ : LinearLaw (residual (ν 0) κ) ξ) (hrs : Rescaling r s) :
    Evolves (flowCoeff ν r s) (shifted ξ κ r s) :=
  moves_positive h hk hξ hrs.1 fun _ ht => spread_pos hk.pos r hrs.2.1 ht.le

/-- The path with no extra smoothing satisfies the evolution at every t > 0. -/
theorem moves_original (h : MomentFlow ν) (hk : Reserve (ν 0) κ)
    (hξ : LinearLaw (residual (ν 0) κ) ξ) :
    Evolves (fun t => diffusivity (ν t)) (fun t => mix (ξ t) (shrink κ) (lost κ t)) := by
  have hp (t : ℝ) (ht : 0 < t) : 0 < spread κ 1 0 t := by
    simpa [spread] using lost_pos hk.pos ht
  have hm := moves_positive h hk hξ zero_lt_one hp
  have he : flowCoeff ν 1 0 = fun t => diffusivity (ν t) := by
    funext t i
    simp [flowCoeff,smoothedCoeff]
  have hu : shifted ξ κ 1 0 = fun t => mix (ξ t) (shrink κ) (lost κ t) := by
    funext t
    simp [shifted,spread]
  rw [he,hu] at hm
  exact hm

theorem normalized_smooth (h : MomentFlow ν) (hac : ν 0 ≪ volume) (ht : 0 < t) :
    ∃ ρ, Density ρ ∧ ν t = densityMeasure ρ ∧ ContDiff ℝ ∞ ρ ∧ ∀ x, 0 < ρ x := by
  obtain ⟨κ,hk⟩ := reserve_exists h.dim (h.normal 0 le_rfl) hac
  obtain ⟨ξ,hξ,he⟩ := residual_solution h.dim (h.normal 0 le_rfl) hk
  let _ := hξ.prob t ht.le
  have hp := lost_pos hk.pos ht
  exact ⟨_, density_mix _ hp, remove_auxiliary h hk hξ he ht (fun _ _ hrs => moves h hk hξ hrs),
    smooth_mix _ _ hp, fun x => mix_pos x _ _ hp⟩

/-- Undo the change of velocity and the mass-dependent change of time. -/
theorem smooth_slice (h : DensitySolution f) (ht : 0 < t) :
    ∃ ρ, Density ρ ∧ f t =ᵐ[volume] ρ ∧ ContDiff ℝ ∞ ρ ∧ ∀ x, 0 < ρ x := by
  have hm : 0 < initialMass f := h.positive
  have hk := inv_pos.mpr hm
  obtain ⟨P,hg,hs⟩ := h.normalize
  obtain ⟨ρ,hρ,he,hreg,hp⟩ :=
    normalized_smooth (hg.weakEq.momentFlow hs) (density_ac _) (mul_pos hm ht)
  rw [P.path_density hk, Similarity.path, inv_mul_cancel_left₀ hm.ne'] at he
  let v := P.symm.density (initialMass f)⁻¹⁻¹ ρ
  have hvalid := P.symm.density_valid (inv_pos.mpr hk) hρ
  have he' : densityMeasure (f t) = densityMeasure v := by
    unfold v
    rw [P.symm.density_image (inv_pos.mpr hk), ← he, P.image_symm hk]
    rfl
  refine ⟨v, hvalid, ((h.slices t ht.le).canonical_ae rfl).symm.trans
    (hvalid.canonical_ae he'), ?_, ?_⟩
  · exact contDiff_const.mul (hreg.comp P.symm.symm.smooth)
  · exact fun x => mul_pos (mul_pos (inv_pos.mpr hk) P.symm.jac_pos) (hp _)

end
end Landau.Velocity.ArticleFlow

namespace Article
open MeasureTheory Set Filter Topology Landau
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {t : ℝ}

/-- Regularity is a conclusion for positive time, not a premise of the equation. -/
theorem Weak.smooth_slice (hw : Weak f f₀) (hd : 2 ≤ d) (hm : 0 < mass f₀) (ht : 0 < t) :
    ∃ h, h =ᵐ[volume] f t ∧ ContDiff ℝ ∞ h ∧ ∀ v, 0 < h v := by
  have hi := (Paper.solution_iff hd).mp (weak_iff.mp hw)
  have hden := hi.toSolution.asDensity (by rw [integral_congr_ae hw.initial]; exact hm)
  obtain ⟨h, _, he, hs, hp⟩ := Velocity.ArticleFlow.smooth_slice hden ht
  exact ⟨h, he.symm.trans (hi.slices _ ht.le).ae, hs, hp⟩

end
end Article
