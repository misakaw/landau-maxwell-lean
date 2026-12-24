module

public import SemanticAudit.RoughInput

@[expose] public section

namespace Article

open MeasureTheory Set Filter Topology Landau
open scoped ContDiff ENNReal

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- A finite positive-mass input can be put in normalized coordinates without losing its
regularity, compact support, or finite positive closed dissipation. Compact support also rules
out every strictly positive classical representative of the rescaled density. -/
theorem rescale_input {d : ℕ} (hd : 2 ≤ d) {h : V d → ℝ} (ha : Admissible h)
    (hc : Continuous h) (hk : HasCompactSupport h) (hp : ∀ x, 0 ≤ h x)
    (hm : 0 < mass h) (hD : 0 < Dcl h) (hf : Dcl h ≠ ⊤) :
    ∃ k : V d → ℝ, Admissible k ∧ Normalized k ∧ Continuous k ∧ HasCompactSupport k ∧
      (∀ x, 0 ≤ k x) ∧ (¬ ∃ H p, Represents H p k) ∧ 0 < Dcl k ∧ Dcl k ≠ ⊤ := by
  let hSlice : Velocity.JQHL.Slice h :=
    Paper.admissible_iff.mp (admissible_iff.mp ha)
  let hρ : Velocity.Density h := ⟨hSlice.mass_fin, hp⟩
  have hmass : Velocity.mass (Velocity.densityMeasure h) = mass h := by
    simpa only [Article.mass] using hρ.mass_eq
  obtain ⟨P, hStd₀⟩ := hρ.normalization hd hSlice.second (by rw [hmass]; exact hm)
  let c : ℝ := (mass h)⁻¹
  have hcpos : 0 < c := inv_pos.mpr hm
  have hStd : Velocity.Standard (P.image c (Velocity.densityMeasure h)) := by
    simpa only [c, hmass] using hStd₀
  let k : V d → ℝ := P.density c h
  have hkρ : Velocity.Density k := by
    simpa only [k] using P.density_valid hcpos hρ
  have hkStd : Velocity.Standard (Velocity.densityMeasure k) := by
    rw [show k = P.density c h from rfl, P.density_image hcpos h]
    exact hStd
  have hkSecond : Integrable (fun x => k x * Velocity.r2 x) := by
    apply hkρ.integrable_iff.mp
    exact hkStd.toSecondMoments.total.integrable
  have hkSlice : Velocity.JQHL.Slice k :=
    ⟨ae_of_all _ hkρ.nonneg, hkρ.integrable, hkSecond⟩
  have hkAdm : Admissible k := admissible_iff.mpr (Paper.admissible_iff.mpr hkSlice)
  have hkNorm : Normalized k := standard_normalized_density hkρ hkStd
  have hkcont : Continuous k := by
    change Continuous (fun x => c * P.jac * h (P.symm.act x))
    exact (continuous_const.mul continuous_const).mul (hc.comp P.symm.continuous)
  have hkcompact : HasCompactSupport k := by
    change HasCompactSupport ((fun _ : V d => c * P.jac) * (h ∘ P.symm.act))
    exact (P.symm.compact hk).mul_left
  have hkpos : ∀ x, 0 ≤ k x := hkρ.nonneg
  have hnonrep : ¬ ∃ H p, Represents H p k := by
    intro hrep
    rcases hrep with ⟨H, p, hEq, hScore⟩
    obtain ⟨R, hRpos, hRbound⟩ := hkcompact.isBounded.exists_pos_norm_le
    let i : Fin d := ⟨0, by omega⟩
    let x : V d := (R + 1) • Pi.single i (1 : ℝ)
    have hRplus : 0 < R + 1 := by linarith
    have hxnorm : ‖x‖ = R + 1 := by
      change ‖(R + 1) • Pi.single i (1 : ℝ)‖ = R + 1
      rw [norm_smul, Pi.norm_single]
      simp [Real.norm_eq_abs, abs_of_pos hRplus]
    have hxout : x ∉ tsupport k := by
      intro hx
      have hbound := hRbound x hx
      rw [hxnorm] at hbound
      linarith
    have hkx : k x = 0 := image_eq_zero_of_notMem_tsupport hxout
    have hHcont : Continuous H := by
      have heq : H = fun y => Real.exp (Real.log (H y)) := by
        funext y
        exact (Real.exp_log (hScore.positive y)).symm
      rw [heq]
      exact Real.continuous_exp.comp hScore.logDiff.continuous
    have heq : H = k := (Continuous.ae_eq_iff_eq volume hHcont hkcont).mp hEq
    have hxEq := congrFun heq x
    rw [hkx] at hxEq
    exact (ne_of_gt (hScore.positive x)) hxEq
  have hDimage : Dcl k = (ENNReal.ofReal c)^2 * Dcl h := by
    rw [Dcl_eq_closed hkAdm, Dcl_eq_closed ha]
    exact P.closedD_image hcpos hρ
  have hDpos : 0 < Dcl k := by
    rw [hDimage]
    positivity
  have hDfinite : Dcl k ≠ ⊤ := by
    rw [hDimage]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hf
  exact ⟨k, hkAdm, hkNorm, hkcont, hkcompact, hkpos, hnonrep, hDpos, hDfinite⟩

end
end Article
