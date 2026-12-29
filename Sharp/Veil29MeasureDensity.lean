module
public import Sharp.Veil29WeightedSquare
public import Sharp.Veil29ScalePath
public import Landau.Gaussian
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

def jointScalePath {Ω : Type*} [MeasurableSpace Ω]
    (σ τ : Ω → ℝ) (q : ℝ) (ω : Ω) : ℝ :=
  σ ω + q * (τ ω - σ ω)

def jointScaleComponent {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (q : ℝ) (x : Space 1) (ω : Ω) : ℝ :=
  gauss (d := 1) (jointScalePath σ τ q ω ^ 2) x

def jointScaleDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (σ τ : Ω → ℝ)
    (q : ℝ) (x : Space 1) : ℝ :=
  ∫ ω, jointScaleComponent σ τ q x ω ∂μ

theorem jointScalePath_lower {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (c q : ℝ) (ω : Ω) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : Real.sqrt c ≤ σ ω) (hτ : Real.sqrt c ≤ τ ω) :
    Real.sqrt c ≤ jointScalePath σ τ q ω := by
  rw [jointScalePath, show σ ω + q * (τ ω - σ ω) = (1-q)*σ ω+q*τ ω by ring]
  have hq : 0 ≤ 1-q := by linarith
  have h1 := mul_le_mul_of_nonneg_left hσ hq
  have h2 := mul_le_mul_of_nonneg_left hτ hq0
  calc
    Real.sqrt c = (1-q)*Real.sqrt c+q*Real.sqrt c := by ring
    _ ≤ (1-q)*σ ω+q*τ ω := add_le_add h1 h2

theorem jointScaleComponent_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    [IsFiniteMeasure μ] (σ τ : Ω → ℝ) (q : ℝ) (x : Space 1) (c : ℝ)
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ) :
    Integrable (jointScaleComponent σ τ q x) μ := by
  have hm : Measurable (jointScaleComponent σ τ q x) := by
    unfold jointScaleComponent jointScalePath Landau.Velocity.gauss
    fun_prop
  have hscale : ∀ ω, Real.sqrt c ≤ jointScalePath σ τ q ω := fun ω =>
    jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω)
  have hbound : ∀ ω, ‖jointScaleComponent σ τ q x ω‖ ≤
      (Real.sqrt (Real.pi * (2*c)))⁻¹ := by
    intro ω
    have hs : 0 < jointScalePath σ τ q ω :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hscale ω)
    have hs2 : 0 < jointScalePath σ τ q ω ^ 2 := sq_pos_of_pos hs
    have hvar : c ≤ jointScalePath σ τ q ω ^ 2 := by
      have hroot0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
      have hscale0 : 0 ≤ jointScalePath σ τ q ω := le_trans hroot0 (hscale ω)
      have hsq := (sq_le_sq₀ hroot0 hscale0).2 (hscale ω)
      rw [Real.sq_sqrt hc.le] at hsq
      exact hsq
    have hden : Real.sqrt (Real.pi * (2*c)) ≤
        Real.sqrt (Real.pi * (2*jointScalePath σ τ q ω ^ 2)) := by
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_left hvar (by positivity :
        0 ≤ 2 * Real.pi)]
    have hdenpos : 0 < Real.sqrt (Real.pi * (2*c)) := by positivity
    have hdenpos2 : 0 < Real.sqrt (Real.pi *
        (2*jointScalePath σ τ q ω ^ 2)) := by positivity
    have hinv : (Real.sqrt (Real.pi *
          (2*jointScalePath σ τ q ω ^ 2)))⁻¹ ≤
        (Real.sqrt (Real.pi * (2*c)))⁻¹ :=
      (inv_le_inv₀ hdenpos2 hdenpos).2 hden
    change |gauss (d := 1) (jointScalePath σ τ q ω ^ 2) x| ≤
      (Real.sqrt (Real.pi * (2*c)))⁻¹
    rw [abs_of_pos (gauss_pos x hs2)]
    exact (gauss_bound (d := 1) x hs2).trans (by simpa using hinv)
  exact (integrable_const ((Real.sqrt (Real.pi * (2*c)))⁻¹)).mono'
    hm.aestronglyMeasurable (ae_of_all _ hbound)

theorem jointScaleDensity_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (σ τ : Ω → ℝ) (q : ℝ) (x : Space 1) (c : ℝ)
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ) :
    0 < jointScaleDensity μ σ τ q x := by
  have hI : Integrable (jointScaleComponent σ τ q x) μ :=
    jointScaleComponent_integrable (μ := μ) σ τ q x c hc hq0 hq1 hσ hτ hσm hτm
  have hnon : ∀ ω, 0 ≤ jointScaleComponent σ τ q x ω := by
    intro ω
    exact (gauss_pos x (sq_pos_of_pos (lt_of_lt_of_le
      (Real.sqrt_pos.mpr hc)
      (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))))).le
  have hsupp : Function.support (jointScaleComponent σ τ q x) = Set.univ := by
    ext ω
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    change gauss (d := 1) (jointScalePath σ τ q ω ^ 2) x ≠ 0
    have hw : 0 < jointScalePath σ τ q ω :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
        (jointScalePath_lower σ τ c q ω hq0 hq1 (hσ ω) (hτ ω))
    exact ne_of_gt (gauss_pos x (sq_pos_of_pos hw))
  unfold jointScaleDensity
  rw [integral_pos_iff_support_of_nonneg (hnon) hI, hsupp, measure_univ]
  norm_num

end Veil29
end
end Landau.Sharp
