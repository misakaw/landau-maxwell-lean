module

public import Landau.Paper

@[expose] public section

/-! Entropy balance in the original variables, without assuming
a normalized input or time differentiability of the given density. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {d : ℕ} {ρ σ : Space d → ℝ} {f : ℝ → Space d → ℝ} {k m s t : ℝ}

theorem entropyIntegrand_congr (he : ρ =ᵐ[volume] σ) :
    entropyIntegrand ρ =ᵐ[volume] entropyIntegrand σ :=
  he.mono fun _ h => by simp only [entropyIntegrand,h]

theorem Similarity.entropy_of_image (P : Similarity d) (hk : 0 < k)
    (hr : Density ρ) (hi : Integrable (entropyIntegrand (P.density k ρ))) :
    Integrable (entropyIntegrand ρ) ∧
    (∫ x, entropyIntegrand ρ x) =
      k⁻¹ * (∫ x, entropyIntegrand (P.density k ρ) x) -
        Real.log (k*P.jac) * mass (densityMeasure ρ) := by
  have hj := P.jac_pos
  have he : entropyIntegrand ρ =
      fun x => (k*P.jac)⁻¹ * entropyIntegrand (P.density k ρ) (P.act x)
        - Real.log (k*P.jac) * ρ x := by
    funext x
    rw [entropyIntegrand,entropyIntegrand,P.density_act]
    by_cases hz : ρ x = 0
    · simp [hz]
    rw [Real.log_mul (mul_pos hk hj).ne' hz]
    field_simp
    ring
  have h₁ := (P.integrable_comp hi).const_mul (k*P.jac)⁻¹
  have h₂ := hr.integrable.const_mul (Real.log (k*P.jac))
  rw [he,integral_sub h₁ h₂,integral_const_mul,integral_const_mul,P.integral_comp,hr.mass_eq]
  exact ⟨h₁.sub h₂,by field_simp⟩

/-- Both endpoint changes use the same additive constant. -/
theorem DensitySolution.entropy_coordinates (h : DensitySolution f) :
    ∃ (ν : Curve d) (C : ℝ), MeasureEstimates ν ∧ ∀ t, 0 < t →
      Integrable (entropyIntegrand (f t)) ∧
      (∫ x, entropyIntegrand (f t) x) = initialMass f * entropyAt ν (initialMass f*t) - C ∧
      (closedD (f t)).toReal = initialMass f ^ 2 * dissipationAt ν (initialMass f*t) := by
  let m := initialMass f
  have hm : 0 < m := h.positive
  obtain ⟨P,hg,hs⟩ := h.normalize
  let g := P.densityFlow m⁻¹ f
  let ν := densityPath g
  have hν : MeasureEstimates ν := hg.weakEq.measure_estimates hs.normalized
  refine ⟨ν,Real.log (m⁻¹ * P.jac)*m,hν,?_⟩
  intro t ht
  have hh : g (m*t) = P.density m⁻¹ (f t) := by
    rw [show g = P.densityFlow m⁻¹ f from rfl,Similarity.densityFlow,inv_mul_cancel_left₀ hm.ne']
  have he : canonicalDensity (ν (m*t)) =ᵐ[volume] P.density m⁻¹ (f t) :=
    (P.density_valid (inv_pos.mpr hm) (h.slices t ht.le)).canonical_ae
      (congrArg densityMeasure hh)
  have hi := (hν.entropy (m*t) (mul_pos hm ht)).congr (entropyIntegrand_congr he)
  obtain ⟨hu,ha⟩ := P.entropy_of_image (inv_pos.mpr hm) (h.slices t ht.le) hi
  have hmass : mass (densityMeasure (f t)) = m := h.weakEq.mass_eq ht.le
  rw [inv_inv,hmass,← integral_congr_ae (entropyIntegrand_congr he)] at ha
  refine ⟨hu,ha,?_⟩
  change (closedD (f t)).toReal = m^2 * (closedD (canonicalDensity (ν (m*t)))).toReal
  rw [closedD_congr he,P.closedD_image (inv_pos.mpr hm) (h.slices t ht.le),
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_pos.mpr hm).le]
  field_simp

theorem DensitySolution.loss_original (h : DensitySolution f) (hs : 0 < s) (hst : s < t) :
    (∫ x, entropyIntegrand (f s) x) - (∫ x, entropyIntegrand (f t) x) =
      ∫ u in Icc s t, (closedD (f u)).toReal := by
  obtain ⟨ν,C,hν,hu⟩ := h.entropy_coordinates
  let m := initialMass f
  have hm : 0 < m := h.positive
  have hst' := mul_lt_mul_of_pos_left hst hm
  rw [(hu s hs).2.1,(hu t (hs.trans hst)).2.1,sub_sub_sub_cancel_right,
    ← mul_sub,hν.balance (mul_pos hm hs) hst',integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hst'.le,
    ← intervalIntegral.smul_integral_comp_mul_left (dissipationAt ν) m,
    smul_eq_mul,← mul_assoc,← sq,intervalIntegral.integral_of_le hst.le,
    ← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu'
  exact (hu u (hs.trans_le hu'.1)).2.2.symm

end
end Landau.Velocity
