module

public import SemanticAudit.Direct
public import SemanticAudit.Dissipation
public import Landau.Paper

@[expose] public section

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {h : V d → ℝ} {g : V d → V d} {p : V d → V d}

/-- The paper's quadratic form is pointwise nonnegative in dimensions at least two. -/
theorem qform_nonneg (hd : 2 ≤ d) (z x : V d) : 0 ≤ qform z x := by
  rw [qform_eq]
  exact Landau.Paper.form_nonneg hd z x

/-- Both sides of the distributional identity are genuine integrals against
compactly supported smooth tests. -/
theorem Gradient.integrals (hh : Admissible h) (hg : Gradient h g) (i : Fin d)
    {φ : V d → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun v => g v i * φ v) ∧
      Integrable (fun v => Real.sqrt (rep h v) * derivAt i φ v) := by
  have hgi : LocallyIntegrable (fun v => g v i) volume := (local_iff g).mp hg.1 i
  have hleft : Integrable (fun v => g v i * φ v) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      hgi.integrable_smul_right_of_hasCompactSupport hs.continuous hc
  let hr : Landau.Velocity.Density (rep h) := {
    integrable := hh.2.1.congr (nonnegative_rep hh).symm
    nonneg := fun v => le_max_right (h v) 0
  }
  have hsqrt : MemLp (fun v => Real.sqrt (rep h v)) 2 volume := hr.sqrt_mem
  have hDcont : Continuous (fun v => derivAt i φ v) := by
    unfold derivAt
    have h := hs.continuous_fderiv_apply (E := V d) (by simp)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hDcompact : HasCompactSupport (fun v => derivAt i φ v) :=
    hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)
  have hDmem : MemLp (fun v => derivAt i φ v) 2 volume :=
    hDcont.memLp_of_hasCompactSupport (p := 2) hDcompact
  exact ⟨hleft, hsqrt.integrable_mul hDmem⟩

/-- The pairing with any continuous compactly supported test is integrable. -/
theorem Admissible.pairing_integrable (hh : Admissible h) {φ : V d → ℝ}
    (hs : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun v => h v * φ v) := by
  have hφ : MemLp φ ⊤ volume := hs.memLp_of_hasCompactSupport (p := ⊤) hc
  have hφh : Integrable (fun v => φ v * h v) volume := by
    change Integrable (φ * h) volume
    exact hh.2.1.mul_of_top_right hφ
  simpa only [mul_comm] using hφh
/-- The real-valued integrand used by the closed gradient cost is nonnegative
at every pair, including where the original density h is negative. -/
theorem gradientCost_integrand_nonneg (hd : 2 ≤ d) (z : V d × V d) :
    0 ≤ rep h z.2 * qform (z.1 - z.2) (g z.1) :=
  mul_nonneg (le_max_right (h z.2) 0) (qform_nonneg hd _ _)

/-- Under a classical score, the real-valued integrand in the classical
Fisher production is nonnegative pointwise. -/
theorem classicalD_integrand_nonneg (hd : 2 ≤ d) (hc : ClassicalScore h p)
    (z : V d × V d) :
    0 ≤ h z.1 * h z.2 * qform (z.1 - z.2) (p z.1 - p z.2) := by
  exact mul_nonneg (mul_nonneg (hc.positive z.1).le (hc.positive z.2).le)
    (qform_nonneg hd _ _)

/-- The untruncated real integrand in Tabary's formula is pointwise nonnegative. -/
theorem TabaryD_integrand_nonneg (hd : 2 ≤ d) (hc : ClassicalScore h p)
    (z : V d × V d) :
    0 ≤ (∑ i, ∑ j, a (z.1-z.2) i j *
        (pairGradient h z.1 z.2 i * pairGradient h z.1 z.2 j)) * h z.1 * h z.2 := by
  rw [contraction]
  exact mul_nonneg
    (mul_nonneg (qform_nonneg hd _ _) (hc.positive z.1).le)
    (hc.positive z.2).le

/-- The closed-cost real integrand is measurable on the product space under the
stated distributional-gradient hypothesis. -/
theorem gradientCost_integrand_aemeasurable (hh : Admissible h) (hg : Gradient h g) :
    AEMeasurable
      (fun z : V d × V d => rep h z.2 * qform (z.1-z.2) (g z.1))
      (volume.prod volume) := by
  have hr : AEMeasurable (rep h) volume :=
    hh.2.1.aemeasurable.congr (nonnegative_rep hh).symm
  have hpairs : AEMeasurable (fun z : V d × V d => (z.1-z.2,g z.1))
      (volume.prod volume) :=
    (continuous_fst.sub continuous_snd).aemeasurable.prodMk
      (hg.1.aestronglyMeasurable.aemeasurable.comp_fst)
  have hform' := continuous_form.measurable.comp_aemeasurable hpairs
  have hform : AEMeasurable
      (fun z : V d × V d => qform (z.1-z.2) (g z.1)) (volume.prod volume) := by
    apply hform'.congr
    exact ae_of_all _ fun z => (qform_eq _ _).symm
  exact (hr.comp_snd).mul hform

/-- The classical real integrand is measurable on the product space. -/
theorem classicalD_integrand_aemeasurable (hc : ClassicalScore h p) :
    AEMeasurable
      (fun z : V d × V d => h z.1 * h z.2 *
        qform (z.1-z.2) (p z.1-p z.2)) (volume.prod volume) := by
  have hcont : Continuous h := by
    have he : h = fun x => Real.exp (Real.log (h x)) := by
      funext x
      exact (Real.exp_log (hc.positive x)).symm
    rw [he]
    exact Real.continuous_exp.comp hc.logDiff.continuous
  have hm : AEMeasurable h volume := hcont.measurable.aemeasurable
  have hpairs : AEMeasurable (fun z : V d × V d =>
      (z.1-z.2,p z.1-p z.2)) (volume.prod volume) :=
    (continuous_fst.sub continuous_snd).aemeasurable.prodMk
      (hc.measurable.comp_fst.sub hc.measurable.comp_snd)
  have hform' := continuous_form.measurable.comp_aemeasurable hpairs
  have hform : AEMeasurable
      (fun z : V d × V d => qform (z.1-z.2) (p z.1-p z.2))
      (volume.prod volume) := by
    apply hform'.congr
    exact ae_of_all _ fun z => (qform_eq _ _).symm
  exact ((hm.comp_fst).mul (hm.comp_snd)).mul hform

/-- Tabary's untruncated real integrand is measurable whenever its log score is
represented by a classical score. -/
theorem TabaryD_integrand_aemeasurable (hc : ClassicalScore h p) :
    AEMeasurable
      (fun z : V d × V d =>
        (∑ i, ∑ j, a (z.1-z.2) i j *
          (pairGradient h z.1 z.2 i * pairGradient h z.1 z.2 j)) * h z.1 * h z.2)
      (volume.prod volume) := by
  have hcl := classicalD_integrand_aemeasurable hc
  apply hcl.congr
  filter_upwards [] with z
  rw [contraction, hc.pair_eq]
  ring

end
end Article
