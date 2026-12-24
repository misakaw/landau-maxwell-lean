module

public import SemanticAudit.Source
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

namespace Article

open MeasureTheory
open scoped ContDiff

noncomputable section

set_option autoImplicit false

/-- Integration by parts in one coordinate, requiring only local integrability of the
possibly rough derivative. -/
theorem directional_ibp {d : ℕ} {u : V d → ℝ} (i : Fin d)
    (hu : Differentiable ℝ u)
    (hl : LocallyIntegrable (derivAt i u) volume)
    (φ : V d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ v, derivAt i u v * φ v) = -(∫ v, u v * derivAt i φ v) := by
  let Dφ : V d → ℝ := fun v => fderiv ℝ φ v (Pi.single i 1)
  have hDφ_cont : Continuous Dφ := by
    unfold Dφ
    have h := hφ.continuous_fderiv_apply (E := V d) (by simp)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hDφ_compact : HasCompactSupport Dφ := by
    simpa [Dφ] using hk.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)
  have hu_loc : LocallyIntegrable u volume := hu.continuous.locallyIntegrable
  have h_deriv_u : Integrable (fun v => φ v * derivAt i u v) volume := by
    simpa [smul_eq_mul, mul_comm] using
      hl.integrable_smul_left_of_hasCompactSupport hφ.continuous hk
  have h_u_derivφ : Integrable (fun v => u v * Dφ v) volume := by
    simpa [smul_eq_mul] using
      hu_loc.integrable_smul_right_of_hasCompactSupport hDφ_cont hDφ_compact
  have h_uφ : Integrable (fun v => φ v * u v) volume := by
    simpa [smul_eq_mul, mul_comm] using
      hu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hk
  have h_fderivφ_u :
      Integrable (fun v => fderiv ℝ φ v (Pi.single i 1) * u v) volume := by
    simpa [Dφ, mul_comm] using h_u_derivφ
  have h_φ_fderivu :
      Integrable (fun v => φ v * fderiv ℝ u v (Pi.single i 1)) volume := by
    simpa [derivAt] using h_deriv_u
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ) (g := u) (v := Pi.single i 1)
    h_fderivφ_u h_φ_fderivu h_uφ
    (fun x _ => (hφ.differentiable (by simp)).differentiableAt)
    (fun x _ => hu.differentiableAt)
  simpa [Dφ, derivAt, mul_comm] using hparts

end
end Article
