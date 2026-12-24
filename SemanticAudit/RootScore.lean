module

public import SemanticAudit.Score
public import SemanticAudit.Anchors
public import SemanticAudit.FTC

@[expose] public section

/-! Everywhere differentiable log density: identify the root field without requiring a continuous derivative. -/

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

theorem Admissible.congr (hh : Admissible h) (he : h =ᵐ[volume] k) : Admissible k := by
  refine ⟨?_, hh.2.1.congr he, hh.2.2.congr ((EventuallyEq.refl _ _).mul he)⟩
  filter_upwards [he, hh.1] with x h₁ h₂
  rwa [← h₁]

theorem ClassicalScore.density (hc : ClassicalScore h p) (hh : Admissible h) :
    Density h := ⟨hh.2.1, fun v => (hc.positive v).le⟩

theorem ClassicalScore.exp_log (hc : ClassicalScore h p) :
    densityOf (fun x => Real.log (h x)) = h :=
  funext fun x => Real.exp_log (hc.positive x)

theorem ClassicalScore.continuous (hc : ClassicalScore h p) : Continuous h := by
  rw [← hc.exp_log]
  exact Real.continuous_exp.comp hc.logDiff.continuous

theorem ClassicalScore.root_eq (hc : ClassicalScore h p) :
    sqrtDensity h = root (fun x => Real.log (h x)) := by
  rw [← sqrtDensity_exp, hc.exp_log]

theorem ClassicalScore.root_diff (hc : ClassicalScore h p) : Differentiable ℝ (sqrtDensity h) := by
  rw [hc.root_eq]
  exact fun x => (((hc.logDiff x).hasFDerivAt.const_mul (1/2)).exp).differentiableAt

/-- Candidate weak gradient, with no smoothness of the classical score assumed. -/
def rootField (h : V d → ℝ) (p : V d → V d) (x : V d) :=
  ((1/2 : ℝ) * sqrtDensity h x) • p x

theorem ClassicalScore.root_deriv (hc : ClassicalScore h p) (i : Fin d) :
    derivAt i (sqrtDensity h) = (fun v => rootField h p v i) := by
  funext v
  rw [hc.root_eq, derivAt, rootField, Pi.smul_apply, smul_eq_mul, hc.gradient,
    hc.root_eq, derivAt]
  unfold root
  rw [(((hc.logDiff v).hasFDerivAt.const_mul (1/2)).exp.fderiv)]
  change _ * ((1/2 : ℝ) * _) = _
  rw [← mul_assoc, mul_comm _ (1/2 : ℝ)]
  rfl

theorem ClassicalScore.score_eq (hc : ClassicalScore h p) : weakScore h (rootField h p) = p := by
  funext x i
  have hs : 0 < sqrtDensity h x := Real.sqrt_pos.mpr (hc.positive x)
  simp only [weakScore, rootField, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem root_component (h : V d → ℝ) (p : V d → V d) (c : Channel d) (x : V d) :
    fieldComponent (rootField h p) c x = 1/2 * sqrtDensity h x * fieldComponent p c x := by
  rcases c with i | ⟨i,j⟩
  · rfl
  simp only [fieldComponent,channelField,rootField,skewField,Pi.smul_apply,smul_eq_mul]
  ring

theorem field_measurable (hp : AEMeasurable p volume) (c : Channel d) :
    AEMeasurable (fieldComponent p c) volume := by
  have hv (i : Fin d) : AEMeasurable (fun x => p x i) volume :=
    (measurable_pi_apply i).comp_aemeasurable hp
  rcases c with i | ⟨i,j⟩
  · exact hv i
  exact (((measurable_pi_apply i).aemeasurable).mul (hv j)).sub
    (((measurable_pi_apply j).aemeasurable).mul (hv i))

theorem root_mem (hh : Density h) (hp : AEMeasurable p volume)
    (hm : ∀ c, MemLp (fieldComponent p c) 2 (densityMeasure h)) (c : Channel d) :
    MemLp (fieldComponent (rootField h p) c) 2 volume := by
  have he := funext (root_component h p c)
  rw [he]
  refine (memLp_two_iff_integrable_sq
    ((aemeasurable_const.mul hh.sqrt_mem.aemeasurable).mul
      (field_measurable hp c)).aestronglyMeasurable).mpr ?_
  apply ((hh.integrable_iff.mp (hm c).integrable_sq).const_mul ((1/2 : ℝ)^2)).congr
  refine ae_of_all _ fun v => ?_
  have hs : sqrtDensity h v ^ 2 = h v := Real.sq_sqrt (hh.nonneg v)
  simp only [Pi.mul_apply, mul_pow, hs, mul_assoc]

theorem ClassicalScore.weak_gradient (hc : ClassicalScore h p)
    (hm : ∀ c, MemLp (fieldComponent (rootField h p) c) 2 volume) :
    WeakGradient (sqrtDensity h) (rootField h p) := by
  have hl (i : Fin d) : LocallyIntegrable (fun x => rootField h p x i) volume :=
    (hm (.inl i)).locallyIntegrable (by norm_num)
  refine ⟨hl, ?_⟩
  intro i φ hφ hk
  have hl' := hl i
  rw [← hc.root_deriv i] at hl'
  have ht := directional_ibp i hc.root_diff hl' φ hφ hk
  rw [hc.root_deriv i, partial_eq] at ht
  exact ht

end
end Article
