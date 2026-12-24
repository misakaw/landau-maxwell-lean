module

public import Landau.ImageMeasure

@[expose] public section

/-! Change of variables for arbitrary density representatives and unbounded costs. -/

namespace Landau.Velocity.Similarity
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} (P : Similarity d) {k : ℝ} {ρ u : Space d → ℝ}

theorem integral_comp (f : Space d → ℝ) :
    (∫ x, f (P.act x)) = P.jac * (∫ x, f x) := by
  rw [← P.embedding.integral_map,P.volume_map,integral_smul_measure,
    ENNReal.toReal_ofReal P.jac_pos.le,smul_eq_mul]

theorem lintegral_comp (f : Space d → ℝ≥0∞) :
    (∫⁻ x, f (P.act x)) = ENNReal.ofReal P.jac * (∫⁻ x, f x) := by
  rw [← P.embedding.lintegral_map,P.volume_map,lintegral_smul_measure,smul_eq_mul]

theorem integrable_comp (hu : Integrable u) : Integrable (fun x => u (P.act x)) := by
  apply P.embedding.integrable_map_iff.mp
  rw [P.volume_map]
  exact hu.smul_measure ENNReal.ofReal_ne_top

theorem locally_comp (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (fun x => u (P.act x)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have he : P.act ⁻¹' (P.act '' K) = K := Set.preimage_image_eq _ P.embedding.injective
  have hi : IntegrableOn u (P.act '' K) (volume.map P.act) := by
    rw [IntegrableOn,P.volume_map,Measure.restrict_smul]
    exact (hu.integrableOn_isCompact (hK.image P.continuous)).smul_measure ENNReal.ofReal_ne_top
  rw [P.embedding.integrableOn_map_iff,he] at hi
  exact hi

def density (k : ℝ) (ρ : Space d → ℝ) (y : Space d) :=
  k * P.jac * ρ (P.symm.act y)

theorem density_valid (hk : 0 < k) (h : Density ρ) : Density (P.density k ρ) :=
  ⟨(P.symm.integrable_comp h.integrable).const_mul _,
    fun _ => mul_nonneg (mul_pos hk P.jac_pos).le (h.nonneg _)⟩

theorem density_symm (hk : 0 < k) (ρ : Space d → ℝ) :
    P.symm.density k⁻¹ (P.density k ρ) = ρ := by
  funext x
  simp only [density,P.symm_symm,P.symm_act,P.jac_symm]
  have hj := P.jac_pos
  field_simp

theorem density_act (k : ℝ) (ρ : Space d → ℝ) (x : Space d) :
    P.density k ρ (P.act x) = k * P.jac * ρ x := by
  rw [density,P.symm_act]

theorem sqrt_density_act (hk : 0 < k) (ρ : Space d → ℝ) (x : Space d) :
    sqrtDensity (P.density k ρ) (P.act x) = Real.sqrt (k * P.jac) * sqrtDensity ρ x := by
  rw [sqrtDensity,P.density_act,Real.sqrt_mul (mul_pos hk P.jac_pos).le]
  rfl

theorem set_change (s : Set (Space d)) (f : Space d → ℝ≥0∞) :
    (∫⁻ x in P.act ⁻¹' s, f x) =
      ENNReal.ofReal P.jac * (∫⁻ y in s, f (P.symm.act y)) := by
  have he := P.embedding.lintegral_map (μ := volume.restrict (P.act ⁻¹' s))
    (fun y => f (P.symm.act y))
  rw [← P.embedding.restrict_map,P.volume_map,Measure.restrict_smul,
    lintegral_smul_measure,smul_eq_mul] at he
  simp only [P.symm_act] at he
  exact he.symm

theorem density_image (hk : 0 < k) (ρ : Space d → ℝ) :
    densityMeasure (P.density k ρ) = P.image k (densityMeasure ρ) := by
  ext s hs
  rw [image,smul_apply,smul_eq_mul,Measure.map_apply P.measurable hs,
    densityMeasure,densityMeasure,withDensity_apply _ hs,
    withDensity_apply _ (P.measurable hs),P.set_change]
  simp_rw [density,ENNReal.ofReal_mul (mul_pos hk P.jac_pos).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul hk.le,mul_assoc]

theorem density_mass (hk : 0 < k) (ρ : Space d → ℝ) :
    mass (densityMeasure (P.density k ρ)) = k * mass (densityMeasure ρ) := by
  rw [P.density_image hk,P.image_mass hk]

end
end Landau.Velocity.Similarity
