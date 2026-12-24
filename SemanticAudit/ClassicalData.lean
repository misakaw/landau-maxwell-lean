module

public import SemanticAudit.RootScore
public import SemanticAudit.Collision

@[expose] public section

/-! Identify the direct product integral and derive square integrability from the integral itself. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau Landau.Velocity

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {p : V d → V d}

theorem classicalD_eq (h : V d → ℝ) (p : V d → V d) :
    classicalD h p = collisionD h p := by
  simp only [classicalD, collisionD, qform_eq]
  rfl

theorem admissible_second (hh : Admissible h) :
    SecondMoments (densityMeasure h) :=
  (Paper.admissible_iff.mp (admissible_iff.mp hh)).second

theorem ClassicalScore.differential_control (hd : 2 ≤ d) (hh : Admissible h)
    (hc : ClassicalScore h p) (hf : classicalD h p ≠ ⊤) :
    WeakGradient (sqrtDensity h) (rootField h p) ∧
    ∀ c, MemLp (fieldComponent (rootField h p) c) 2 volume := by
  rw [classicalD_eq, collisionD_eq hh hc.measurable] at hf
  have hρ := hc.density hh
  have ha := ArticleFlow.anchor_ae hd hρ (admissible_second hh) hc.positive hc.measurable hf
  have hm := root_mem hρ hc.measurable (ArticleFlow.from_anchors hd ha)
  exact ⟨hc.weak_gradient hm, hm⟩

theorem ClassicalScore.smooth_score (hp : ∀ v, 0 < h v) (hs : ContDiff ℝ ∞ h) :
    ClassicalScore h (fun x i => derivAt i (fun y => Real.log (h y)) x) := by
  have hlog := hs.log (fun x => (hp x).ne')
  refine ⟨hp, ?_, hlog.differentiable (by simp), fun _ _ => rfl⟩
  apply Continuous.aemeasurable
  refine continuous_pi fun i => ?_
  simp only [partial_eq]
  exact (smooth_D i hlog).continuous

end
end Article
