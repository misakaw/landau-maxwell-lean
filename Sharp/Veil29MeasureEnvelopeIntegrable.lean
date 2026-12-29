module
public import Sharp.Veil29Algebra
@[expose] public section
namespace Landau.Sharp
open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- A bounded posterior density and a square-integrable scale displacement
make the Gaussian score envelope integrable at each fixed observation. -/
theorem measure_path_envelope_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p w δ : Ω → ℝ) (x c P : ℝ)
    (hc : 0 < c)
    (hpMeas : Measurable p) (hwMeas : Measurable w)
    (hδMeas : Measurable δ)
    (hp0 : ∀ ω, 0 ≤ p ω) (hpBound : ∀ ω, p ω ≤ P)
    (hw : ∀ ω, Real.sqrt c ≤ w ω)
    (hδ2 : Integrable (fun ω => δ ω ^ 2) μ) :
    Integrable (fun ω => p ω * (δ ω ^ 2 / c ^ 2 *
      ((x / w ω)^2 * envelope ((x / w ω)^2)))) μ := by
  let R : ℝ := x ^ 2 / c
  let C : ℝ := P * (R * (18 + (22 / 9 : ℝ) * R ^ 2) / c ^ 2)
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hwPos : ∀ ω, 0 < w ω := fun ω =>
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hw ω)
  have hwSq : ∀ ω, c ≤ w ω ^ 2 := by
    intro ω
    have hroot0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    have hw0 : 0 ≤ w ω := le_trans hroot0 (hw ω)
    have hh := (sq_le_sq₀ hroot0 hw0).2 (hw ω)
    rw [Real.sq_sqrt hc.le] at hh
    exact hh
  have hyBound : ∀ ω, 0 ≤ (x / w ω)^2 ∧ (x / w ω)^2 ≤ R := by
    intro ω
    constructor
    · positivity
    · dsimp [R]
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg x) hc (hwSq ω)
  have henvBound : ∀ y, 0 ≤ y → y ≤ R →
      y * envelope y ≤ R * (18 + (22 / 9 : ℝ) * R ^ 2) := by
    intro y hy0 hyR
    have henv : envelope y ≤ 18 + (22 / 9 : ℝ) * R ^ 2 := by
      unfold envelope
      have hySq : y ^ 2 ≤ R ^ 2 := by nlinarith
      have h1 : (y - 1)^2 ≤ 2 * (y^2 + 1) := by nlinarith [sq_nonneg (y + 1)]
      have h2 : (1 - y / 6)^2 ≤ 2 * (1 + y^2 / 36) := by
        nlinarith [sq_nonneg (1 + y / 6)]
      nlinarith [h1, h2, hySq]
    have henv0 : 0 ≤ envelope y := by
      unfold envelope
      positivity
    calc
      y * envelope y ≤ R * envelope y := mul_le_mul_of_nonneg_right hyR henv0
      _ ≤ R * (18 + (22 / 9 : ℝ) * R ^ 2) := mul_le_mul_of_nonneg_left henv hR0
  have hEnvMeas : Measurable envelope := by
    have hcont : Continuous envelope := by unfold envelope; fun_prop
    exact hcont.measurable
  have hmeas : Measurable (fun ω => p ω * (δ ω ^ 2 / c ^ 2 *
      ((x / w ω)^2 * envelope ((x / w ω)^2)))) := by
    fun_prop
  have hdom : ∀ ω, ‖p ω * (δ ω ^ 2 / c ^ 2 *
      ((x / w ω)^2 * envelope ((x / w ω)^2)))‖ ≤ C * δ ω ^ 2 := by
    intro ω
    have hy := hyBound ω
    have hEnv := henvBound ((x / w ω)^2) hy.1 hy.2
    have hEnv0 : 0 ≤ envelope ((x / w ω)^2) := by
      unfold envelope
      positivity
    have hT0 : 0 ≤ p ω * (δ ω ^ 2 / c ^ 2 *
        ((x / w ω)^2 * envelope ((x / w ω)^2))) :=
      mul_nonneg (hp0 ω) (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg c))
        (mul_nonneg hy.1 hEnv0))
    rw [Real.norm_eq_abs, abs_of_nonneg hT0]
    dsimp [C, R]
    calc
      _ = p ω * (δ ω ^ 2 *
          ((x / w ω)^2 * envelope ((x / w ω)^2)) / c ^ 2) := by ring
      _ ≤ p ω * (δ ω ^ 2 *
          (R * (18 + (22 / 9 : ℝ) * R ^ 2)) / c ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hEnv (sq_nonneg (δ ω))) (sq_nonneg c))
          (hp0 ω)
      _ ≤ P * (δ ω ^ 2 *
          (R * (18 + (22 / 9 : ℝ) * R ^ 2)) / c ^ 2) := by
        apply mul_le_mul_of_nonneg_right (hpBound ω)
        positivity
      _ = P * (R * (18 + (22 / 9 : ℝ) * R ^ 2) / c ^ 2) * δ ω ^ 2 := by ring
  have hdomInt : Integrable (fun ω => C * δ ω ^ 2) μ := hδ2.const_mul C
  exact hdomInt.mono' hmeas.aestronglyMeasurable (ae_of_all _ hdom)

end Veil29
end
end Landau.Sharp
