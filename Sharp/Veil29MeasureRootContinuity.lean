module
public import Sharp.Veil29MeasureRootBound
public import Mathlib.Analysis.Calculus.LineDeriv.Measurable
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

private theorem jointScale_component_uniform_bound
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ) (q : ℝ)
    (x : Space 1) (c : ℝ) (hc : 0 < c)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω) :
    ∀ ω, ‖jointScaleComponent σ τ q x ω‖ ≤
      (Real.sqrt (Real.pi * (2*c)))⁻¹ := by
  intro ω
  have hw : Real.sqrt c ≤ jointScalePath σ τ q ω :=
    jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω)
  have hwpos : 0 < jointScalePath σ τ q ω :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc) hw
  have hw2 : c ≤ jointScalePath σ τ q ω ^ 2 := by
    have h0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    have hw0 : 0 ≤ jointScalePath σ τ q ω := le_trans h0 hw
    have hsq := (sq_le_sq₀ h0 hw0).2 hw
    rwa [Real.sq_sqrt hc.le] at hsq
  have hden : Real.sqrt (Real.pi * (2*c)) ≤
      Real.sqrt (Real.pi * (2*jointScalePath σ τ q ω ^ 2)) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ 2*Real.pi)]
  have hden0 : 0 < Real.sqrt (Real.pi * (2*c)) := by positivity
  have hden1 : 0 < Real.sqrt (Real.pi *
      (2*jointScalePath σ τ q ω ^ 2)) := by positivity
  have hinv := (inv_le_inv₀ hden1 hden0).2 hden
  change |gauss (d := 1) (jointScalePath σ τ q ω ^ 2) x| ≤ _
  rw [abs_of_pos (gauss_pos x (sq_pos_of_pos hwpos))]
  exact (gauss_bound (d := 1) x (sq_pos_of_pos hwpos)).trans (by simpa using hinv)

/-- The actual root-score path is continuous in interpolation time, including
both endpoints, for every fixed observation. -/
theorem jointScaleRootScorePath_continuousOn
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (σ τ : Ω → ℝ) (x : Space 1) (reference c : ℝ)
    (hc : 0 < c) (hσ : ∀ ω, Real.sqrt c ≤ σ ω)
    (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ) :
    ContinuousOn (fun q => jointScaleRootScorePath μ σ τ x reference q)
      (Icc (0:ℝ) 1) := by
  have hDcont : ContinuousOn (fun q => jointScaleDensity μ σ τ q x) (Icc (0:ℝ) 1) := by
    apply continuousOn_of_dominated
    · intro q hq
      exact (jointScaleComponent_measurable σ τ hσm hτm q x).aestronglyMeasurable
    · intro q hq
      filter_upwards [] with ω
      exact (jointScale_component_uniform_bound σ τ q x c hc hq.1 hq.2 hσ hτ ω)
    · exact integrable_const ((Real.sqrt (Real.pi * (2*c)))⁻¹)
    · filter_upwards [] with ω
      have hscale : ∀ q ∈ Icc (0:ℝ) 1, 0 < jointScalePath σ τ q ω := by
        intro q hq
        exact lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
          (jointScalePath_lower σ τ c q ω hq.1 hq.2 (hσ ω) (hτ ω))
      have hqcont : ContinuousOn (fun q => jointScalePath σ τ q ω) (Icc (0:ℝ) 1) := by
        unfold jointScalePath
        fun_prop
      have hsq : ContinuousOn (fun q => jointScalePath σ τ q ω ^ 2) (Icc (0:ℝ) 1) :=
        hqcont.pow 2
      have hden : ∀ q ∈ Icc (0:ℝ) 1,
          Real.sqrt (Real.pi * (2*jointScalePath σ τ q ω ^ 2)) ≠ 0 := by
        intro q hq
        have hw := hscale q hq
        positivity
      have harg : ContinuousOn
          (fun q => -(r2 x) / (2*jointScalePath σ τ q ω ^ 2)) (Icc (0:ℝ) 1) := by
        exact continuousOn_const.div (continuousOn_const.mul hsq) (by
          intro q hq
          have hw := hscale q hq
          positivity)
      have hexp : ContinuousOn
          (fun q => Real.exp (-(r2 x) / (2*jointScalePath σ τ q ω ^ 2)))
          (Icc (0:ℝ) 1) := Real.continuous_exp.continuousOn.comp harg
            (fun _ _ => Set.mem_univ _)
      unfold jointScaleComponent Landau.Velocity.gauss
      have hargden : ContinuousOn
          (fun q => Real.pi * (2*jointScalePath σ τ q ω ^ 2)) (Icc (0:ℝ) 1) := by
        fun_prop
      have hroot : ContinuousOn
          (fun q => Real.sqrt (Real.pi * (2*jointScalePath σ τ q ω ^ 2)))
          (Icc (0:ℝ) 1) := Real.continuous_sqrt.continuousOn.comp hargden
            (fun _ _ => Set.mem_univ _)
      convert (hroot.inv₀ hden).mul hexp using 1
      ext q
      simp
  have hNcont : ContinuousOn (fun q => jointScaleScoreNumerator μ σ τ q x)
      (Icc (0:ℝ) 1) := by
    have hbound : Integrable (fun _ : Ω =>
        (Real.sqrt (Real.pi * (2*c)))⁻¹ * (|x 0| / c)) μ := integrable_const _
    apply continuousOn_of_dominated
    · intro q hq
      exact (jointScaleScoreComponent_measurable σ τ hσm hτm q x).aestronglyMeasurable
    · intro q hq
      filter_upwards [] with ω
      have hw := jointScalePath_lower σ τ c q ω hq.1 hq.2 (hσ ω) (hτ ω)
      have hwpos : 0 < jointScalePath σ τ q ω :=
        lt_of_lt_of_le (Real.sqrt_pos.mpr hc) hw
      have hw2 : c ≤ jointScalePath σ τ q ω ^ 2 := by
        have h0 := Real.sqrt_nonneg c
        have hsq := (sq_le_sq₀ h0 (le_trans h0 hw)).2 hw
        rwa [Real.sq_sqrt hc.le] at hsq
      have hgauss := jointScale_component_uniform_bound σ τ q x c hc hq.1 hq.2 hσ hτ ω
      have hnum : |-(x 0) / jointScalePath σ τ q ω ^ 2| ≤ |x 0| / c := by
        rw [abs_div, abs_neg]
        rw [abs_of_pos (sq_pos_of_pos hwpos)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hc hw2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hgauss hnum (abs_nonneg _) (by positivity)
    · exact hbound
    · filter_upwards [] with ω
      have hqcont : ContinuousOn (fun q => jointScalePath σ τ q ω) (Icc (0:ℝ) 1) := by
        unfold jointScalePath
        fun_prop
      have hscale : ∀ q ∈ Icc (0:ℝ) 1, 0 < jointScalePath σ τ q ω := by
        intro q hq
        exact lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
          (jointScalePath_lower σ τ c q ω hq.1 hq.2 (hσ ω) (hτ ω))
      have hsq : ContinuousOn (fun q => jointScalePath σ τ q ω ^ 2) (Icc (0:ℝ) 1) :=
        hqcont.pow 2
      have hdiv : ContinuousOn (fun q => -(x 0) / jointScalePath σ τ q ω ^ 2)
          (Icc (0:ℝ) 1) := continuousOn_const.div hsq (fun q hq => (pow_ne_zero 2 (hscale q hq).ne') )
      have hgauss : ContinuousOn (fun q => jointScaleComponent σ τ q x ω)
          (Icc (0:ℝ) 1) := by
        have hden : ∀ q ∈ Icc (0:ℝ) 1,
            Real.sqrt (Real.pi * (2*jointScalePath σ τ q ω ^ 2)) ≠ 0 := by
          intro q hq
          have hw := hscale q hq
          positivity
        have harg : ContinuousOn
            (fun q => -(r2 x) / (2*jointScalePath σ τ q ω ^ 2)) (Icc (0:ℝ) 1) := by
          exact continuousOn_const.div (continuousOn_const.mul hsq) (by
            intro q hq
            have hw := hscale q hq
            positivity)
        have hexp : ContinuousOn
            (fun q => Real.exp (-(r2 x) / (2*jointScalePath σ τ q ω ^ 2)))
            (Icc (0:ℝ) 1) := Real.continuous_exp.continuousOn.comp harg
              (fun _ _ => Set.mem_univ _)
        unfold jointScaleComponent Landau.Velocity.gauss
        have hargden : ContinuousOn
            (fun q => Real.pi * (2*jointScalePath σ τ q ω ^ 2)) (Icc (0:ℝ) 1) := by
          fun_prop
        have hroot : ContinuousOn
            (fun q => Real.sqrt (Real.pi * (2*jointScalePath σ τ q ω ^ 2)))
            (Icc (0:ℝ) 1) := Real.continuous_sqrt.continuousOn.comp hargden
              (fun _ _ => Set.mem_univ _)
        convert (hroot.inv₀ hden).mul hexp using 1
        ext q
        simp
      exact hgauss.mul hdiv
  have hDpos : ∀ q ∈ Icc (0:ℝ) 1, 0 < jointScaleDensity μ σ τ q x := by
    intro q hq
    exact jointScaleDensity_pos σ τ q x c hc hq.1 hq.2 hσ hτ hσm hτm
  have hscore : ContinuousOn (fun q => jointScaleScore μ σ τ q x) (Icc (0:ℝ) 1) := by
    unfold jointScaleScore
    exact hNcont.div hDcont (fun q hq => (hDpos q hq).ne')
  have hsqrt : ContinuousOn (fun q => Real.sqrt (jointScaleDensity μ σ τ q x))
      (Icc (0:ℝ) 1) := Real.continuous_sqrt.continuousOn.comp hDcont
        (fun q hq => Set.mem_univ _)
  exact hsqrt.mul (hscore.sub continuousOn_const)

/-- Joint measurability of the density as a function of observation and time. -/
theorem jointScaleDensity_jointMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (σ τ : Ω → ℝ) (hσm : Measurable σ) (hτm : Measurable τ) :
    Measurable (fun p : Space 1 × ℝ => jointScaleDensity μ σ τ p.2 p.1) := by
  have hx : Measurable (fun p : (Space 1 × ℝ) × Ω => r2 p.1.1) :=
    Landau.Velocity.smooth_r2.continuous.measurable.comp
      (measurable_fst.comp measurable_fst)
  have hkernel : Measurable (fun p : (Space 1 × ℝ) × Ω =>
      jointScaleComponent σ τ p.1.2 p.1.1 p.2) := by
    unfold jointScaleComponent jointScalePath Landau.Velocity.gauss
    fun_prop (disch := first | exact hx | assumption)
  have hsm : StronglyMeasurable (fun p : Space 1 × ℝ =>
      ∫ ω, jointScaleComponent σ τ p.2 p.1 ω ∂μ) :=
    hkernel.stronglyMeasurable.integral_prod_right'
  simpa only [jointScaleDensity] using hsm.measurable

/-- Joint measurability of the score numerator. -/
theorem jointScaleScoreNumerator_jointMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (σ τ : Ω → ℝ) (hσm : Measurable σ) (hτm : Measurable τ) :
    Measurable (fun p : Space 1 × ℝ => jointScaleScoreNumerator μ σ τ p.2 p.1) := by
  have hx : Measurable (fun p : (Space 1 × ℝ) × Ω => r2 p.1.1) :=
    Landau.Velocity.smooth_r2.continuous.measurable.comp
      (measurable_fst.comp measurable_fst)
  have hkernel : Measurable (fun p : (Space 1 × ℝ) × Ω =>
      jointScaleComponent σ τ p.1.2 p.1.1 p.2 *
        (-(p.1.1 0) / jointScalePath σ τ p.1.2 p.2 ^ 2)) := by
    unfold jointScaleComponent jointScalePath Landau.Velocity.gauss
    fun_prop (disch := first | exact hx | assumption)
  have hsm : StronglyMeasurable (fun p : Space 1 × ℝ =>
      ∫ ω, jointScaleComponent σ τ p.2 p.1 ω *
        (-(p.1 0) / jointScalePath σ τ p.2 ω ^ 2) ∂μ) :=
    hkernel.stronglyMeasurable.integral_prod_right'
  simpa only [jointScaleScoreNumerator] using hsm.measurable

/-- Joint measurability of the actual score. -/
theorem jointScaleScore_jointMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (σ τ : Ω → ℝ) (hσm : Measurable σ) (hτm : Measurable τ) :
    Measurable (fun p : Space 1 × ℝ => jointScaleScore μ σ τ p.2 p.1) := by
  unfold jointScaleScore
  exact (jointScaleScoreNumerator_jointMeasurable (μ := μ) σ τ hσm hτm).div
    (jointScaleDensity_jointMeasurable (μ := μ) σ τ hσm hτm)

set_option maxHeartbeats 2000000
/-- Joint measurability of the true root-score path with a measurable
reference score. -/
theorem jointScaleRootScorePath_measurable_of_reference
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ]
    (σ τ : Ω → ℝ) (reference : Space 1 → ℝ)
    (hσm : Measurable σ) (hτm : Measurable τ) (href : Measurable reference) :
    Measurable (fun p : Space 1 × ℝ =>
      jointScaleRootScorePath μ σ τ p.1 (reference p.1) p.2) := by
  have hscore := jointScaleScore_jointMeasurable (μ := μ) σ τ hσm hτm
  have hscore2 : Measurable (fun p : Space 1 × ℝ =>
      jointScaleScore μ σ τ p.2 p.1 - reference p.1) :=
    hscore.sub (href.comp measurable_fst)
  have hsqrt : Measurable (fun p : Space 1 × ℝ =>
      Real.sqrt (jointScaleDensity μ σ τ p.2 p.1)) :=
    Real.continuous_sqrt.measurable.comp
      (jointScaleDensity_jointMeasurable (μ := μ) σ τ hσm hτm)
  change Measurable (fun p : Space 1 × ℝ =>
    Real.sqrt (jointScaleDensity μ σ τ p.2 p.1) *
      (jointScaleScore μ σ τ p.2 p.1 - reference p.1))
  exact hsqrt.mul hscore2

end Veil29
end
end Landau.Sharp
