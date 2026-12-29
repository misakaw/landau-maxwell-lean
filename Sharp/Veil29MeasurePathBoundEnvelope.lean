module
public import Sharp.Veil29MeasureScaledJensenAuto
@[expose] public section
namespace Landau.Sharp
open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

def measurePathCoefficient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p q w v δ : Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  2 * x * δ ω / w ω ^ 3 + δ ω / w ω * ((x / w ω)^2 - 1) *
    (-x / w ω ^ 2 + x / 2 *
      ((∫ z, p z / w z ^ 2 ∂μ) + (∫ z, q z / v z ^ 2 ∂μ)))

def measurePathTarget {Ω : Type*} [MeasurableSpace Ω]
    (p w δ : Ω → ℝ) (x c : ℝ) (ω : Ω) : ℝ :=
  p ω * (δ ω ^ 2 / c ^ 2 * ((x / w ω)^2 * envelope ((x / w ω)^2)))

/-- General-measure version of the finite posterior path derivative bound.
The two posterior laws can differ; the coupled scales enter only through
their common lower bound and the displacement envelope. -/
theorem measure_posterior_path_derivative_sq_le_of_envelope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p q w v δ : Ω → ℝ) (x c : ℝ)
    (hc : 0 < c)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hpNon : 0 ≤ᵐ[μ] p) (hqNon : 0 ≤ᵐ[μ] q)
    (hpMass : ∫ ω, p ω ∂μ = 1) (hqMass : ∫ ω, q ω ∂μ = 1)
    (hw : ∀ ω, Real.sqrt c ≤ w ω)
    (hv : ∀ ω, Real.sqrt c ≤ v ω)
    (hpInv : Integrable (fun ω => p ω / w ω ^ 2) μ)
    (hqInv : Integrable (fun ω => q ω / v ω ^ 2) μ)
    (hCoeff : AEStronglyMeasurable
      (measurePathCoefficient μ p q w v δ x) μ)
    (hTarget : Integrable (measurePathTarget p w δ x c) μ) :
    (∫ ω, p ω * measurePathCoefficient μ p q w v δ x ω ∂μ)^2 ≤
      ∫ ω, p ω * (δ ω ^ 2 / c ^ 2 *
        ((x / w ω)^2 * envelope ((x / w ω)^2))) ∂μ := by
  let n : Ω → ℝ := fun ω => x / w ω
  let a : Ω → ℝ := fun ω => c / w ω ^ 2
  let b : ℝ := c / 2 *
    ((∫ ω, p ω / w ω ^ 2 ∂μ) + (∫ ω, q ω / v ω ^ 2 ∂μ))
  have hcpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hwPos : ∀ ω, 0 < w ω := fun ω => lt_of_lt_of_le hcpos (hw ω)
  have hvPos : ∀ ω, 0 < v ω := fun ω => lt_of_lt_of_le hcpos (hv ω)
  have hwSq : ∀ᵐ ω ∂μ, c ≤ w ω ^ 2 := by
    filter_upwards [] with ω
    have hω := hw ω
    nlinarith [sq_nonneg (w ω - Real.sqrt c), Real.sq_sqrt hc.le]
  have hvSq : ∀ᵐ ω ∂μ, c ≤ v ω ^ 2 := by
    filter_upwards [] with ω
    have hω := hv ω
    nlinarith [sq_nonneg (v ω - Real.sqrt c), Real.sq_sqrt hc.le]
  have ha0 : ∀ᵐ ω ∂μ, 0 ≤ a ω := by
    filter_upwards [] with ω
    have hω := hwPos ω
    dsimp [a]
    positivity
  have ha1 : ∀ᵐ ω ∂μ, a ω ≤ 1 := by
    filter_upwards [] with ω
    have hs : c ≤ w ω ^ 2 := by
      nlinarith [sq_nonneg (w ω - Real.sqrt c), Real.sq_sqrt hc.le, hw ω]
    have hpw := hwPos ω
    dsimp [a]
    exact (div_le_one (sq_pos_of_pos hpw)).2 hs
  have hpInvLe : (∫ ω, p ω / w ω ^ 2 ∂μ) ≤ 1 / c := by
    calc
      _ ≤ ∫ ω, p ω / c ∂μ := integral_mono_ae hpInv
        ((hp.const_mul c⁻¹).congr (ae_of_all _ fun ω => by ring)) (by
        filter_upwards [hpNon, hwSq] with ω hω hscale
        exact div_le_div_of_nonneg_left hω hc hscale)
      _ = 1 / c := by
        calc
          _ = c⁻¹ * (∫ ω, p ω ∂μ) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards with ω
            ring
          _ = 1 / c := by rw [hpMass]; ring
  have hqInvLe : (∫ ω, q ω / v ω ^ 2 ∂μ) ≤ 1 / c := by
    calc
      _ ≤ ∫ ω, q ω / c ∂μ := integral_mono_ae hqInv
        ((hq.const_mul c⁻¹).congr (ae_of_all _ fun ω => by ring)) (by
        filter_upwards [hqNon, hvSq] with ω hω hscale
        exact div_le_div_of_nonneg_left hω hc hscale)
      _ = 1 / c := by
        calc
          _ = c⁻¹ * (∫ ω, q ω ∂μ) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards with ω
            ring
          _ = 1 / c := by rw [hqMass]; ring
  have hb0 : 0 ≤ b := by
    dsimp [b]
    exact mul_nonneg (div_nonneg hc.le (by norm_num))
      (add_nonneg (integral_nonneg_of_ae (Filter.Eventually.mono hpNon fun ω hω =>
        div_nonneg hω (sq_nonneg (w ω))))
        (integral_nonneg_of_ae (Filter.Eventually.mono hqNon fun ω hω =>
          div_nonneg hω (sq_nonneg (v ω)))))
  have hb1 : b ≤ 1 := by
    dsimp [b]
    have hs := add_le_add hpInvLe hqInvLe
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ c / 2)
    have heq : c / 2 * (1 / c + 1 / c) = (1:ℝ) := by
      field_simp [hc.ne']
      norm_num
    exact hm.trans_eq heq
  let f : Ω → ℝ := fun ω => δ ω / c * n ω *
    (a ω * (3 - n ω ^ 2) + b * (n ω ^ 2 - 1))
  have hfEq : (fun ω => 2 * x * δ ω / w ω ^ 3 +
      δ ω / w ω * ((x / w ω)^2 - 1) *
        (-x / w ω ^ 2 + x / 2 *
          ((∫ z, p z / w z ^ 2 ∂μ) + (∫ z, q z / v z ^ 2 ∂μ))) ) = f := by
    funext ω
    dsimp [f, a, b, n]
    field_simp [hc.ne', (hwPos ω).ne']
    ring
  have hfEq' : (fun ω => measurePathCoefficient μ p q w v δ x ω) = f := by
    simpa [measurePathCoefficient] using hfEq
  have hqMeas : AEStronglyMeasurable f μ := hCoeff.congr
    (ae_of_all _ fun ω => by rw [congrFun hfEq' ω])
  have hTargetJ : Integrable (fun ω => p ω *
      ((δ ω / c)^2 * n ω ^ 2 * envelope (n ω ^ 2))) μ := by
    apply hTarget.congr
    filter_upwards [] with ω
    dsimp [measurePathTarget, n]
    field_simp [hc.ne']
  have hJensen := measure_weighted_scaled_bracket_sq_le_of_envelope p n
    (fun ω => δ ω / c) a b hp hpNon hpMass hqMeas hTargetJ
    ha0 ha1 hb0 hb1
  have hleft : (∫ ω, p ω * f ω ∂μ) =
      ∫ ω, p ω * (2 * x * δ ω / w ω ^ 3 +
        δ ω / w ω * ((x / w ω)^2 - 1) *
          (-x / w ω ^ 2 + x / 2 *
            ((∫ z, p z / w z ^ 2 ∂μ) + (∫ z, q z / v z ^ 2 ∂μ))) ) ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [← congrFun hfEq ω]
  have hleft' : (∫ ω, p ω * f ω ∂μ) =
      ∫ ω, p ω * measurePathCoefficient μ p q w v δ x ω ∂μ := by
    simpa [measurePathCoefficient] using hleft
  rw [← hleft']
  calc
    _ ≤ ∫ ω, p ω * ((δ ω / c)^2 * n ω ^ 2 * envelope (n ω ^ 2)) ∂μ := by
      simpa [f] using hJensen
    _ = ∫ ω, p ω * (δ ω ^ 2 / c ^ 2 *
          ((x / w ω)^2 * envelope ((x / w ω)^2))) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      dsimp [n]
      field_simp [hc.ne']

end Veil29
end
end Landau.Sharp
