module
public import Sharp.Veil29MeasureDensity
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

def jointScaleScoreNumerator {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (σ τ : Ω → ℝ) (q : ℝ) (x : Space 1) : ℝ :=
  ∫ ω, jointScaleComponent σ τ q x ω *
    (-(x 0) / jointScalePath σ τ q ω ^ 2) ∂μ

def jointScaleScore {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (σ τ : Ω → ℝ) (q : ℝ) (x : Space 1) : ℝ :=
  jointScaleScoreNumerator μ σ τ q x / jointScaleDensity μ σ τ q x

theorem jointScaleScoreNumerator_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (σ τ : Ω → ℝ) (q : ℝ) (x : Space 1) (c : ℝ)
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ) :
    Integrable (fun ω => jointScaleComponent σ τ q x ω *
      (-(x 0) / jointScalePath σ τ q ω ^ 2)) μ := by
  have hR : Integrable (jointScaleComponent σ τ q x) μ :=
    jointScaleComponent_integrable (μ := μ) σ τ q x c hc hq0 hq1 hσ hτ hσm hτm
  have hF : Measurable (fun ω => -(x 0) / jointScalePath σ τ q ω ^ 2) := by
    unfold jointScalePath
    fun_prop
  have hscale : ∀ ω, Real.sqrt c ≤ jointScalePath σ τ q ω := fun ω =>
    jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω)
  have hbound : ∀ ω, ‖jointScaleComponent σ τ q x ω *
        (-(x 0) / jointScalePath σ τ q ω ^ 2)‖ ≤
      (Real.sqrt (Real.pi * (2*c)))⁻¹ * (|x 0| / c) := by
    intro ω
    have hw : 0 < jointScalePath σ τ q ω :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hscale ω)
    have hw2 : 0 < jointScalePath σ τ q ω ^ 2 := sq_pos_of_pos hw
    have hvar : c ≤ jointScalePath σ τ q ω ^ 2 := by
      have hroot0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
      have hscale0 : 0 ≤ jointScalePath σ τ q ω := le_trans hroot0 (hscale ω)
      have hh := (sq_le_sq₀ hroot0 hscale0).2 (hscale ω)
      rw [Real.sq_sqrt hc.le] at hh
      exact hh
    have hden : Real.sqrt (Real.pi * (2*c)) ≤
        Real.sqrt (Real.pi * (2*jointScalePath σ τ q ω ^ 2)) := by
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ 2*Real.pi)]
    have hdenpos : 0 < Real.sqrt (Real.pi * (2*c)) := by positivity
    have hdenpos2 : 0 < Real.sqrt
        (Real.pi * (2*jointScalePath σ τ q ω ^ 2)) := by positivity
    have hinv : (Real.sqrt (Real.pi *
          (2*jointScalePath σ τ q ω ^ 2)))⁻¹ ≤
        (Real.sqrt (Real.pi * (2*c)))⁻¹ :=
      (inv_le_inv₀ hdenpos2 hdenpos).2 hden
    have hgauss : ‖jointScaleComponent σ τ q x ω‖ ≤
        (Real.sqrt (Real.pi * (2*c)))⁻¹ := by
      change |gauss (d := 1) (jointScalePath σ τ q ω ^ 2) x| ≤ _
      rw [abs_of_pos (gauss_pos x hw2)]
      exact (gauss_bound (d := 1) x hw2).trans (by simpa using hinv)
    have hscore : |-(x 0) / jointScalePath σ τ q ω ^ 2| ≤ |x 0| / c := by
      rw [abs_div, abs_neg, abs_of_pos hw2]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hc hvar
    calc
      ‖jointScaleComponent σ τ q x ω *
          (-(x 0) / jointScalePath σ τ q ω ^ 2)‖ =
          ‖jointScaleComponent σ τ q x ω‖ *
            |-(x 0) / jointScalePath σ τ q ω ^ 2| := by
          simp only [norm_mul, Real.norm_eq_abs]
      _ ≤ (Real.sqrt (Real.pi * (2*c)))⁻¹ * (|x 0| / c) :=
        mul_le_mul hgauss hscore (abs_nonneg _) (by positivity)
  have hprod : AEStronglyMeasurable (fun ω => jointScaleComponent σ τ q x ω *
      (-(x 0) / jointScalePath σ τ q ω ^ 2)) μ := hR.aestronglyMeasurable.mul
        hF.aestronglyMeasurable
  exact (integrable_const ((Real.sqrt (Real.pi * (2*c)))⁻¹ * (|x 0| / c))).mono'
    hprod (ae_of_all _ hbound)

end Veil29
end
end Landau.Sharp
