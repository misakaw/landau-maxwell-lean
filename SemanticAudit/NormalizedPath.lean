module

public import SemanticAudit.Version
public import SemanticAudit.Moving
public import SemanticAudit.JointPositive

@[expose] public section

/-! Space and time regularity from the Gaussian representation. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ}

variable {ν ξ : Curve d} {κ : ℝ}

/-- With the variance reserve, both space and time regularity hold on the
whole positive half-line, even for the unsmoothed original measure path. -/
theorem normalized_path (h : MomentFlow ν) (hac : ν 0 ≪ volume) :
    ∃ U G : Path d, Joint (Ioi 0) U ∧
      ContinuousOn (Function.uncurry G) (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) ∧
      (∀ t, 0 < t → ∀ x, HasDerivAt (fun s => U s x) (G t x) t) ∧
      (∀ t, 0 < t → Density (U t) ∧ ν t = densityMeasure (U t)) := by
  obtain ⟨κ,hk⟩ := reserve_exists h.dim (h.normal 0 le_rfl) hac
  obtain ⟨ξ,hξ,he⟩ := residual_solution h.dim (h.normal 0 le_rfl) hk
  let U : Path d := fun t => mix (ξ t) (shrink κ) (lost κ t)
  let M := fun t => diffusivity (ν t)
  let G : Path d := fun t => generator (fieldWeights M t) (U t)
  have hpos (t : ℝ) (ht : 0 < t) := lost_pos hk.pos ht
  have hc : Continuous (lost κ) := by unfold lost; fun_prop
  have hJ : Joint (Ioi 0) U :=
    variable_joint_pos hξ (shrink κ) hc.continuousOn hpos
  refine ⟨U,G,hJ,generator_joint_pos (M := M) hJ (fun i =>
    (h.coefficient_cont i).mono Ioi_subset_Ici_self), fun t ht x =>
    moves_original h hk hξ x t ht,?_⟩
  intro t ht
  let _ := hξ.prob t ht.le
  exact ⟨density_mix _ (hpos t ht),
    remove_auxiliary h hk hξ he ht (fun _ _ hrs => moves h hk hξ hrs)⟩

end
end Landau.Velocity.ArticleFlow

namespace Article
open MeasureTheory Set Filter Topology Landau
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ}

/-- A representative at every fixed time, with the prescribed value at zero. -/
theorem Weak.positive_version (hw : Weak f f₀) (hd : 2 ≤ d) (hn : Normalized f₀) :
    ∃ U G, PositiveVersion f U G ∧ U 0 = f₀ := by
  have hsol := (Paper.solution_iff hd).mp (weak_iff.mp hw)
  have hs : Velocity.Standard (Velocity.densityPath f 0) := by
    rw [Velocity.densityPath, Velocity.densityMeasure_congr hw.initial]
    exact (normalized_iff hw.input).mp hn
  obtain ⟨U,G,hU,hG,hder,he⟩ := Velocity.ArticleFlow.normalized_path
    (hsol.toSolution.weak.momentFlow hs) (Velocity.density_ac _)
  let H : ℝ → V d → ℝ := fun t => if 0 < t then U t else f₀
  have hh (t : ℝ) (ht : 0 < t) : H t = U t := by simp [H,ht]
  have hzero : H 0 = f₀ := by simp [H]
  refine ⟨H,G,⟨?_,?_,?_,hG,?_⟩,hzero⟩
  · intro t ht
    rcases ht.eq_or_lt with rfl | hpos
    · rw [hzero]
      exact hw.initial
    rw [hh t hpos]
    have hh' := hsol.slices t ht
    refine hh'.ae.symm.trans (hh'.representative.ae_unique (he t hpos).1 ?_)
    rw [Velocity.JQHL.rep_measure]
    exact (he t hpos).2
  · intro t ht
    rw [hh t ht]
    exact (hU 0).smooth t ht
  · refine (hU 0).2.congr ?_
    intro p hp
    exact congrFun (hh p.1 hp.1) p.2
  · intro t ht x
    refine (hder t ht x).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs'
    exact congrFun (hh s hs') x

end
end Article
