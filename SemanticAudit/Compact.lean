module

public import SemanticAudit.Rate

@[expose] public section

/-! The compact-test collision integral is continuous up to zero for any positive-mass solution. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {μ : Measure (Space d)} {ν : Curve d}
  {φ : Space d → ℝ} {f : ℝ → Space d → ℝ}

/-- Absolute convergence follows from the two moment conditions. -/
theorem absolute_of_second [IsFiniteMeasure μ] (h : SecondMoments μ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => collisionKernel φ p.1 p.2) (μ.prod μ) := by
  have hD (i : Fin d) : HasCompactSupport (D i φ) := hc.fderiv_apply ℝ _
  have hf (i : Fin d) : MemLp (fun p => p.1 i - p.2 i) 2 (μ.prod μ) :=
    ((h.velocity i).comp_fst μ).sub ((h.velocity i).comp_snd μ)
  have ht : Integrable (fun p => r2 (p.1-p.2)) (μ.prod μ) :=
    integrable_finsetSum _ fun i _ => (hf i).integrable_sq
  have ha (i j : Fin d) : Integrable (fun p => tensor (p.1-p.2) i j) (μ.prod μ) := by
    have hi : Integrable (fun p => if i = j then r2 (p.1-p.2) else 0) (μ.prod μ) := by
      by_cases he : i = j
      · simpa only [he,ite_true] using ht
      · simp only [he,ite_false]
        exact integrable_zero _ _ _
    exact (hi.sub ((hf i).integrable_mul (hf j))).div_const _
  have he (i j : Fin d) := compact_bdd_mul (ha i j)
    (smooth_D i (smooth_D j hφ)).continuous ((hD j).fderiv_apply ℝ (e i))
  have hg (i : Fin d) := compact_bdd_mul ((hf i).integrable (by norm_num))
    (smooth_D i hφ).continuous (hD i)
  exact (integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => he i j))).sub
      ((integrable_finsetSum Finset.univ (fun i _ => hg i)).const_mul 2)

theorem compact_cont (h : MomentFlow ν) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContinuousOn (fun t => collision (ν t) φ) (Ici 0) := by
  have hd (i : Fin d) : HasCompactSupport (D i (D i φ)) :=
    (hc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i)
  have hs (i : Fin d) := (smooth_D i (smooth_D i hφ)).continuous
  have h₀ := h.cont _ (smooth_backward 0 hφ).continuous (compact_backward 0 hc)
  have h₁ (i : Fin d) := (h.coefficient_cont i).mul (h.cont _ (hs i) (hd i))
  refine ((continuousOn_finsetSum Finset.univ fun i _ => h₁ i).add h₀).congr ?_
  intro t ht
  let _ := h.finite t ht
  let M := diffusivity (ν t)
  have hi (i : Fin d) : Integrable (fun y => M i*D i (D i φ) y) (ν t) :=
    ((hs i).integrable_of_hasCompactSupport (hd i)).const_mul _
  have hb : Integrable (backward 0 φ) (ν t) :=
    (smooth_backward 0 hφ).continuous.integrable_of_hasCompactSupport (compact_backward 0 hc)
  dsimp only [Pi.add_apply,Pi.mul_apply]
  rw [(h.normal t ht).collision_eq h.dim hφ (h.absolute φ hφ hc t ht)]
  dsimp only [pairing]
  simp_rw [fun y => backward_decompose (diffusivity (ν t)) y φ]
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i)) hb,
    integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul]
  rfl

theorem collision_cont (h : DensitySolution f) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContinuousOn (fun t => collision (densityPath f t) φ) (Ici 0) := by
  have hm : 0 < initialMass f := h.positive
  have hk := inv_pos.mpr hm
  obtain ⟨P,hg,hs⟩ := h.normalize
  have hh := compact_cont (hg.weakEq.momentFlow hs)
    (hφ.comp P.symm.smooth) (P.symm.compact hc)
  have htime : Continuous (fun t : ℝ => initialMass f*t) :=
    continuous_const.mul continuous_id
  have hh' := hh.comp (htime.continuousOn (s := Ici 0)) (fun _ ht => mul_nonneg hm.le ht)
  refine (continuousOn_const (c := ((initialMass f)⁻¹⁻¹)^2) |>.mul hh').congr ?_
  intro t ht
  let _ := hg.weakEq.finite (initialMass f*t) (mul_nonneg hm.le ht)
  dsimp only [Pi.mul_apply,Function.comp_apply]
  rw [← P.symm.image_collision (inv_pos.mpr hk) _ hφ, P.path_density hk, Similarity.path,
    inv_mul_cancel_left₀ hm.ne', P.image_symm hk]

end
end Landau.Velocity.ArticleFlow

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {φ : V d → ℝ}

theorem B_absolute (ha : Admissible h)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (integrand h φ) := by
  let _ := (slice ha).finite
  rw [collision_eq]
  exact ((slice ha).collision_integrable φ).mp
    (Velocity.ArticleFlow.absolute_of_second (slice ha).second hφ hc)

theorem B_measure (ha : Admissible h) (φ : V d → ℝ) :
    B φ h = Velocity.collision (Velocity.densityMeasure h) φ := by
  rw [B, collision_eq]
  exact ((slice ha).collision_eq φ).symm

theorem Weak.B_continuous (hw : Weak f f₀) (hd : 2 ≤ d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContinuousOn (fun t => B φ (f t)) (Ici 0) := by
  rcases hw.mass_nonneg.eq_or_lt with he | hp
  · refine (continuousOn_const (c := (0:ℝ))).congr ?_
    intro t ht
    have he' : integrand (f t) φ =ᵐ[volume] 0 := by
      have hv : ∀ᵐ v ∂(volume : Measure (V d)), f t v = 0 := (hw.vacuum hd he.symm ht).1
      filter_upwards [show ∀ᵐ p : V d × V d ∂volume, f t p.1 = 0 from
        Measure.quasiMeasurePreserving_fst.ae hv] with p hv'
      simp [integrand, hv']
    change (∫ p, integrand (f t) φ p) = 0
    rw [integral_congr_ae he']
    simp
  have hi := (Paper.solution_iff hd).mp (weak_iff.mp hw)
  have hden := hi.toSolution.asDensity (by rw [integral_congr_ae hw.initial]; exact hp)
  apply (Velocity.ArticleFlow.collision_cont hden hφ hc).congr
  intro t ht
  dsimp only [Velocity.densityPath,Velocity.JQHL.positivePart]
  rw [Velocity.JQHL.rep_measure]
  exact B_measure (hw.slices _ ht) φ

theorem Weak.integrated (hw : Weak f f₀) (hd : 2 ≤ d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : 0 ≤ t) :
    IntegrableOn (fun u => B φ (f u)) (Icc 0 t) ∧
    pairing (f t) φ - pairing f₀ φ = ∫ u in Icc 0 t, B φ (f u) := by
  have he : Velocity.TimeEquation (fun u => pairing (f u) φ) (fun u => B φ (f u)) := by
    intro η hη
    obtain ⟨hi,hv⟩ := hw.equation φ hφ hc η ⟨hη.smooth,hη.compact,hη.positive⟩
    exact ⟨hi,hv⟩
  have hi : IntegrableOn (fun u => B φ (f u)) (Icc 0 t) :=
    ((hw.B_continuous hd hφ hc).mono Icc_subset_Ici_self).integrableOn_compact
      (isCompact_Icc (a := 0) (b := t))
  have h₀ : pairing (f 0) φ = pairing f₀ φ :=
    integral_congr_ae (hw.initial.mul (EventuallyEq.refl _ _))
  rw [← h₀]
  exact ⟨hi, he.balance_zero (hw.continuous φ hφ.continuous hc) ht hi⟩

end
end Article
