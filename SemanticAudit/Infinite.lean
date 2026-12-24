module

public import SemanticAudit.Rate

@[expose] public section

/-! Nonvacuity at infinity under all of Tabary's moment constraints. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- The case of infinite initial production also occurs under normalization (5). -/
theorem normalized_infinite_example (hd : 2 ≤ d) :
    ∃ (f₀ : V d → ℝ) (f : ℝ → V d → ℝ), Admissible f₀ ∧ Normalized f₀ ∧ Weak f f₀ ∧
      Dcl f₀ = ⊤ ∧ Tendsto (fun t => Dcl (f t)) (𝓝[>] 0) (𝓝 ⊤) ∧
      ∀ t, 0 < t → Dcl (f t) ≠ ⊤ := by
  obtain ⟨a,u,hw,hm,hTop,_⟩ := infinite_example hd zero_lt_one
  have hi := (Paper.solution_iff hd).mp (weak_iff.mp hw)
  have hm' : (∫ v, u 0 v) = 1 := (integral_congr_ae hw.initial).trans hm
  have hden := hi.toSolution.asDensity (by rw [hm']; exact zero_lt_one)
  let v := Velocity.JQHL.positivePart u
  have hunit : Velocity.initialMass v = 1 := by
    unfold v
    rw [Velocity.initialMass, Velocity.JQHL.positivePart,
      Velocity.JQHL.rep_measure, (hi.slices 0 le_rfl).mass_eq]
    exact hm'
  obtain ⟨P,hg,hs⟩ := hden.normalize
  let g := P.densityFlow (Velocity.initialMass v)⁻¹ v
  obtain ⟨hj,_⟩ := Velocity.JQHL.joint_version hg
  have hb : Weak (fun t => Velocity.ballDensity (Velocity.densityPath g) t) (g 0) :=
    weak_iff.mpr ((Paper.solution_iff hd).mpr hj)
  have hn := standard_normalized_density (hg.slices 0 le_rfl) hs
  have h₀ : Dcl (g 0) = ⊤ := by
    have he := hden.at_scaled_time P (t := 0) le_rfl
    rw [mul_zero] at he
    have hv : Velocity.closedD (v 0) = ⊤ :=
      (Velocity.closedD_congr (hi.slices 0 le_rfl).ae).trans
        ((Dcl_eq_closed (hw.slices 0 le_rfl)).symm.trans (hw.initial_value.trans hTop))
    change Velocity.closedD (g 0) = (ENNReal.ofReal (Velocity.initialMass v)⁻¹)^2 *
      Velocity.closedD (v 0) at he
    rw [Dcl_eq_closed hb.input, he, hunit, hv, inv_one, ENNReal.ofReal_one,one_pow,one_mul]
  exact ⟨g 0, _, hb.input, hn, hb, h₀, by rw [← h₀]; exact hb.initial_trace hd,
    fun _ ht => hb.finite_positive hd ht⟩

end
end Article
