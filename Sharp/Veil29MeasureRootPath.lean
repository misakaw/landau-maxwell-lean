module
public import Sharp.Veil29MeasureLocalDerivatives
public import Sharp.Veil29MeasurePosteriorPath
public import Sharp.Veil29MeasurePath
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- The true root-score derivative is the posterior average of the path
coefficient. The component integrals are differentiated under the arbitrary
label law by the local `L²` domination theorem. -/
theorem jointScaleRootScorePath_deriv_eq_posterior
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ]
    (σ τ : Ω → ℝ) (x : Space 1) (q ε c : ℝ)
    (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1)
    (hε : 0 < ε) (hε0 : ε ≤ q/2) (hε1 : ε ≤ (1-q)/2)
    (hσ : ∀ ω, Real.sqrt c ≤ σ ω) (hτ : ∀ ω, Real.sqrt c ≤ τ ω)
    (hσm : Measurable σ) (hτm : Measurable τ)
    (hδ2 : Integrable (fun ω => (τ ω - σ ω)^2) μ) :
    HasDerivAt (fun z => jointScaleRootScorePath μ σ τ x
        (jointScaleScore μ τ τ 0 x) z)
      (Real.sqrt (jointScaleDensity μ σ τ q x) *
        ∫ ω, jointScalePosteriorDensity μ σ τ q x ω *
          measurePathCoefficient μ
            (jointScalePosteriorDensity μ σ τ q x)
            (jointScalePosteriorDensity μ τ τ 0 x)
            (jointScalePath σ τ q) (jointScalePath τ τ 0)
            (fun ω => τ ω - σ ω) (x 0) ω ∂μ) q := by
  let p : Ω → ℝ := jointScalePosteriorDensity μ σ τ q x
  let zpost : Ω → ℝ := jointScalePosteriorDensity μ τ τ 0 x
  let w : Ω → ℝ := jointScalePath σ τ q
  let v : Ω → ℝ := jointScalePath τ τ 0
  let δ : Ω → ℝ := fun ω => τ ω - σ ω
  let F : Ω → ℝ := fun ω => -(x 0) / w ω ^ 2
  let Fr : Ω → ℝ := fun ω => -(x 0) / v ω ^ 2
  let T : Ω → ℝ := fun ω => δ ω / w ω * ((x 0 / w ω)^2 - 1)
  let G : Ω → ℝ := fun ω => 2 * (x 0) * δ ω / w ω ^ 3
  let D : ℝ := jointScaleDensity μ σ τ q x
  let N : ℝ := jointScaleScoreNumerator μ σ τ q x
  let S : ℝ := jointScaleScore μ σ τ q x
  let Sr : ℝ := jointScaleScore μ τ τ 0 x
  let A : ℝ := ∫ ω, p ω * T ω ∂μ
  let B : ℝ := ∫ ω, p ω * (G ω + T ω * F ω) ∂μ
  have hDpos : 0 < D := by
    dsimp [D]
    exact jointScaleDensity_pos σ τ q x c hc (le_of_lt hq0) (le_of_lt hq1)
      hσ hτ hσm hτm
  have hDne : jointScaleDensity μ σ τ q x ≠ 0 := by
    simpa [D] using hDpos.ne'
  have hRpos : 0 < jointScaleDensity μ τ τ 0 x := by
    exact jointScaleDensity_pos τ τ 0 x c hc (by norm_num) (by norm_num)
      hτ hτ hτm hτm
  have hD := jointScaleDensity_hasDerivAt_of_L2 σ τ x q ε c hc hq0 hq1
    hε hε0 hε1 hσ hτ hσm hτm hδ2
  have hN := jointScaleScoreNumerator_hasDerivAt_of_L2 σ τ x q ε c hc hq0 hq1
    hε hε0 hε1 hσ hτ hσm hτm hδ2
  have hw : ∀ ω, 0 < w ω := fun ω =>
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc)
      (jointScalePath_lower σ τ c q ω (le_of_lt hq0) (le_of_lt hq1)
        (hσ ω) (hτ ω))
  have hv : ∀ ω, 0 < v ω := by
    intro ω
    simpa [v, jointScalePath] using lt_of_lt_of_le
      (Real.sqrt_pos.mpr hc) (hτ ω)
  have hp : Integrable p μ := by
    dsimp [p]
    exact jointScalePosteriorDensity_integrable σ τ q x c hc
      (le_of_lt hq0) (le_of_lt hq1) hσ hτ hσm hτm
  have hpn : 0 ≤ᵐ[μ] p := by
    dsimp [p]
    exact jointScalePosteriorDensity_nonneg σ τ q x c hc
      (le_of_lt hq0) (le_of_lt hq1) hσ hτ hσm hτm
  have hpmass : ∫ ω, p ω ∂μ = 1 := by
    dsimp [p]
    exact jointScalePosteriorDensity_mass σ τ q x c hc
      (le_of_lt hq0) (le_of_lt hq1) hσ hτ hσm hτm
  have hzpost : Integrable zpost μ := by
    dsimp [zpost]
    exact jointScalePosteriorDensity_integrable τ τ 0 x c hc (by norm_num)
      (by norm_num) hτ hτ hτm hτm
  have hznon : 0 ≤ᵐ[μ] zpost := by
    dsimp [zpost]
    exact jointScalePosteriorDensity_nonneg τ τ 0 x c hc (by norm_num)
      (by norm_num) hτ hτ hτm hτm
  have hzMass : ∫ ω, zpost ω ∂μ = 1 := by
    dsimp [zpost]
    exact jointScalePosteriorDensity_mass τ τ 0 x c hc (by norm_num)
      (by norm_num) hτ hτ hτm hτm
  have hpInv : Integrable (fun ω => p ω / w ω ^ 2) μ := by
    simpa [p, w] using jointScale_posterior_inv_integrable
      (μ := μ) σ τ q x c hc (le_of_lt hq0) (le_of_lt hq1) hσ hτ hσm hτm
  have hzInv : Integrable (fun ω => zpost ω / v ω ^ 2) μ := by
    simpa [zpost, v] using jointScale_posterior_inv_integrable
      (μ := μ) τ τ 0 x c hc (by norm_num) (by norm_num) hτ hτ hτm hτm
  have hpF : Integrable (fun ω => p ω * F ω) μ := by
    have hnum := jointScaleScoreNumerator_integrable (μ := μ) σ τ q x c hc
      (le_of_lt hq0) (le_of_lt hq1) hσ hτ hσm hτm
    have hmul := hnum.const_mul D⁻¹
    apply hmul.congr
    filter_upwards [] with ω
    dsimp [p, F, jointScalePosteriorDensity, D, w]
    field_simp [hDne]
  have hzFr : Integrable (fun ω => zpost ω * Fr ω) μ := by
    have hnum := jointScaleScoreNumerator_integrable (μ := μ) τ τ 0 x c hc
      (by norm_num) (by norm_num) hτ hτ hτm hτm
    have hmul := hnum.const_mul (jointScaleDensity μ τ τ 0 x)⁻¹
    apply hmul.congr
    filter_upwards [] with ω
    dsimp [zpost, Fr, jointScalePosteriorDensity, v, jointScalePath]
    field_simp [hRpos.ne']
  have hscore : (∫ ω, p ω * F ω ∂μ) = S := by
    dsimp [S]
    unfold jointScaleScore jointScaleScoreNumerator
    have hEq : (fun ω => p ω * F ω) = fun ω =>
        jointScaleComponent σ τ q x ω *
          (-(x 0) / jointScalePath σ τ q ω ^ 2) * D⁻¹ := by
      funext ω
      dsimp [p, F, D, jointScalePosteriorDensity, w]
      field_simp [D, hDpos.ne']
    rw [hEq, integral_mul_const]
    dsimp [D, jointScaleScoreNumerator, jointScaleScore]
    rw [div_eq_mul_inv]
  have hscoreR : (∫ ω, zpost ω * Fr ω ∂μ) = Sr := by
    dsimp [Sr]
    unfold jointScaleScore jointScaleScoreNumerator
    have hEq : (fun ω => zpost ω * Fr ω) = fun ω =>
        jointScaleComponent τ τ 0 x ω *
          (-(x 0) / jointScalePath τ τ 0 ω ^ 2) *
            (jointScaleDensity μ τ τ 0 x)⁻¹ := by
      funext ω
      dsimp [zpost, Fr, jointScalePosteriorDensity, v, jointScalePath]
      field_simp [hRpos.ne']
    rw [hEq, integral_mul_const]
    rw [div_eq_mul_inv]
  have hscoreInv : S = -(x 0) * ∫ ω, p ω / w ω ^ 2 ∂μ := by
    rw [← hscore]
    calc
      ∫ ω, p ω * F ω ∂μ = ∫ ω, -(x 0) * (p ω / w ω ^ 2) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        dsimp [F]
        ring
      _ = -(x 0) * ∫ ω, p ω / w ω ^ 2 ∂μ := integral_const_mul _ _
  have hscoreRInv : Sr = -(x 0) * ∫ ω, zpost ω / v ω ^ 2 ∂μ := by
    rw [← hscoreR]
    calc
      ∫ ω, zpost ω * Fr ω ∂μ = ∫ ω, -(x 0) * (zpost ω / v ω ^ 2) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        dsimp [Fr]
        ring
      _ = -(x 0) * ∫ ω, zpost ω / v ω ^ 2 ∂μ := integral_const_mul _ _
  have hAint : Integrable (fun ω => p ω * T ω) μ := by
    have hi := hD.1.const_mul D⁻¹
    apply hi.congr
    filter_upwards [] with ω
    have h := jointScaleComponent_hasDerivAt_formula σ τ x q ω (hw ω)
    dsimp [p, T, jointScalePosteriorDensity, D, w, δ]
    rw [h.deriv]
    field_simp [hDne, (hw ω).ne']
  have hBint : Integrable (fun ω => p ω * (G ω + T ω * F ω)) μ := by
    have hi := hN.1.const_mul D⁻¹
    apply hi.congr
    filter_upwards [] with ω
    have h := jointScaleScoreComponent_hasDerivAt_formula σ τ x q ω (hw ω)
    dsimp [p, T, G, F, jointScalePosteriorDensity, D, w, δ]
    rw [h.deriv]
    have hcne : jointScaleComponent σ τ q x ω ≠ 0 := by
      dsimp [jointScaleComponent]
      exact ne_of_gt (gauss_pos x (sq_pos_of_pos (hw ω)))
    field_simp [hDne, (hw ω).ne', hcne]; ring
  have hdEq : (∫ ω, deriv (fun z => jointScaleComponent σ τ z x ω) q ∂μ) =
      D * A := by
    calc
      _ = ∫ ω, jointScaleComponent σ τ q x ω * T ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        have h := jointScaleComponent_hasDerivAt_formula σ τ x q ω (hw ω)
        convert h.deriv using 1; simp [T, δ, w]; ring
      _ = D * A := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with ω
        dsimp [p, D, jointScalePosteriorDensity]
        have hcne : jointScaleComponent σ τ q x ω ≠ 0 := by
          dsimp [jointScaleComponent]
          exact ne_of_gt (gauss_pos x (sq_pos_of_pos (hw ω)))
        field_simp [hDne, (hw ω).ne', hcne]
  have hnEq : (∫ ω, deriv (fun z => jointScaleComponent σ τ z x ω *
      (-(x 0) / jointScalePath σ τ z ω ^ 2)) q ∂μ) = D * B := by
    calc
      _ = ∫ ω, jointScaleComponent σ τ q x ω *
          (G ω + T ω * F ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        have h := jointScaleScoreComponent_hasDerivAt_formula σ τ x q ω (hw ω)
        rw [h.deriv]
        congr 1
        dsimp [T, G, F, δ, w]
        ring
      _ = D * B := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with ω
        dsimp [p, D, jointScalePosteriorDensity]
        have hcne : jointScaleComponent σ τ q x ω ≠ 0 := by
          dsimp [jointScaleComponent]
          exact ne_of_gt (gauss_pos x (sq_pos_of_pos (hw ω)))
        field_simp [hDne, (hw ω).ne', hcne]
  have hroot := jointScaleRootScorePath_hasDerivAt μ σ τ x Sr q
    (∫ ω, deriv (fun z => jointScaleComponent σ τ z x ω) q ∂μ)
    (∫ ω, deriv (fun z => jointScaleComponent σ τ z x ω *
      (-(x 0) / jointScalePath σ τ z ω ^ 2)) q ∂μ)
    hD.2 hN.2 hDpos
  have hNS : N = D * S := by
    change jointScaleScoreNumerator μ σ τ q x =
      jointScaleDensity μ σ τ q x * jointScaleScore μ σ τ q x
    unfold jointScaleScore
    field_simp [hDne]
  have hcoeff : B - A * ((S + Sr) / 2) =
      ∫ ω, p ω * measurePathCoefficient μ p zpost w v δ (x 0) ω ∂μ := by
    have hshift : (x 0) / 2 *
        ((∫ ω, p ω / w ω ^ 2 ∂μ) + (∫ ω, zpost ω / v ω ^ 2 ∂μ)) =
        -((S + Sr) / 2) := by rw [hscoreInv, hscoreRInv]; ring
    have hpoint : ∀ ω, measurePathCoefficient μ p zpost w v δ (x 0) ω =
        G ω + T ω * (F ω - (S + Sr) / 2) := by
      intro ω
      calc
        _ = G ω + T ω * (F ω + (x 0)/2 *
            ((∫ z, p z / w z ^ 2 ∂μ) + (∫ z, zpost z / v z ^ 2 ∂μ))) := by
          simp [measurePathCoefficient, G, T, F, δ, w, v]
      _ = G ω + T ω * (F ω - (S + Sr) / 2) := by rw [hshift]; ring
    calc
      _ = (∫ ω, p ω * (G ω + T ω * F ω) ∂μ) -
            (∫ ω, p ω * T ω ∂μ) * ((S + Sr) / 2) := by rfl
      _ = ∫ ω, p ω * (G ω + T ω * F ω - T ω * ((S + Sr) / 2)) ∂μ := by
        rw [← integral_mul_const, ← integral_sub hBint (hAint.mul_const ((S + Sr) / 2))]
        apply integral_congr_ae
        filter_upwards [] with ω
        ring
      _ = ∫ ω, p ω * measurePathCoefficient μ p zpost w v δ (x 0) ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        rw [hpoint ω]
        ring
  have hcoeff' : B - A * ((S + Sr) / 2) =
      ∫ ω, jointScalePosteriorDensity μ σ τ q x ω *
        measurePathCoefficient μ
          (jointScalePosteriorDensity μ σ τ q x)
          (jointScalePosteriorDensity μ τ τ 0 x)
          (jointScalePath σ τ q) (jointScalePath τ τ 0)
          (fun ω => τ ω - σ ω) (x 0) ω ∂μ := by
    simpa [p, zpost, w, v, δ] using hcoeff
  apply hroot.congr_deriv
  rw [hdEq, hnEq]
  change jointScaleScoreNumerator μ σ τ q x = D * S at hNS
  rw [hNS, ← hcoeff']
  have hsqrt : Real.sqrt (jointScaleDensity μ σ τ q x) ^ 2 =
      jointScaleDensity μ σ τ q x := Real.sq_sqrt (le_of_lt hDpos)
  simp only [D]
  have hcancel : jointScaleDensity μ σ τ q x *
      (Real.sqrt (jointScaleDensity μ σ τ q x))⁻¹ =
        Real.sqrt (jointScaleDensity μ σ τ q x) := by
    calc
      _ = Real.sqrt (jointScaleDensity μ σ τ q x) ^ 2 *
          (Real.sqrt (jointScaleDensity μ σ τ q x))⁻¹ := by rw [hsqrt]
      _ = _ := by
        rw [pow_two]
        field_simp [(Real.sqrt_pos.mpr hDpos).ne']
  field_simp [hDne, (Real.sqrt_pos.mpr hDpos).ne']
  linear_combination (-(A * S) - A * Sr + 2 * B) * hcancel -
    (2 * (A * S - B) *
      (Real.sqrt (jointScaleDensity μ σ τ q x))⁻¹) * hsqrt

end Veil29
end
end Landau.Sharp
