module

public import Landau.WellPosed
public import Landau.Normalization

@[expose] public section

/-! Pullback of existence and uniqueness to arbitrary drift and temperature.
The time change in the inverse map includes the mass factor. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

namespace Similarity
variable (P : Similarity d) {k : ℝ}

theorem image_symm (hk : 0 < k) (μ : Measure (Space d)) :
    P.symm.image k⁻¹ (P.image k μ) = μ := by
  rw [image,image,Measure.map_smul _ P.symm.measurable.aemeasurable,
    Measure.map_map P.symm.measurable P.measurable,smul_smul,
    ← ENNReal.ofReal_mul (inv_pos.mpr hk).le,inv_mul_cancel₀ hk.ne',ENNReal.ofReal_one,one_smul]
  simp [Function.comp_def]

theorem image_injective (hk : 0 < k) : Function.Injective (P.image k) :=
  Function.LeftInverse.injective (g := P.symm.image k⁻¹) (P.image_symm hk)

theorem path_symm (hk : 0 < k) (ν : Curve d) : P.symm.path k⁻¹ (P.path k ν) = ν := by
  funext t
  rw [path,path,mul_inv_cancel_left₀ hk.ne',P.image_symm hk]

theorem path_zero (k : ℝ) (ν : Curve d) : P.path k ν 0 = P.image k (ν 0) := by
  rw [path,mul_zero]

theorem pullback (hk : 0 < k) (h : WellPosed (P.image k μ)) : WellPosed μ := by
  obtain ⟨ν,hv,he,hu⟩ := h
  refine ⟨P.symm.path k⁻¹ ν,hv.image_path _ (inv_pos.mpr hk),?_,?_⟩
  · rw [path_zero,he,P.image_symm hk]
  intro ξ hξ h₀ t ht
  have hf : P.path k ξ 0 = P.image k μ := by rw [path_zero,h₀]
  have ht' : 0 ≤ t := ht
  have hh := hu _ (hξ.image_path P hk) hf
    (show k⁻¹*t ∈ Ici (0:ℝ) from mul_nonneg (inv_pos.mpr hk).le ht')
  rw [path,hh,path,mul_inv_cancel_left₀ hk.ne',P.image_symm hk]

theorem standard_path (hk : 0 < k) (hν : Weak ν) (hs : Standard (P.image k (ν 0))) :
    MomentFlow (P.path k ν) :=
  (hν.image_path P hk).momentFlow (by rw [P.path_zero]; exact hs)

end Similarity

theorem SecondMoments.wellPosed [IsFiniteMeasure μ] (h : SecondMoments μ) (hd : 2 ≤ d)
    (hm : 0 < mass μ) (hs : 0 < Principal.spread μ (Principal.center μ)) :
    WellPosed μ := by
  obtain ⟨P,hP⟩ := Principal.normalization hd h hm hs
  exact P.pullback (inv_pos.mpr hm) (hP.wellPosed hd)

theorem Density.wellPosed {ρ : Space d → ℝ} (h : Density ρ) (hd : 2 ≤ d)
    (h₂ : SecondMoments (densityMeasure ρ)) (hm : 0 < mass (densityMeasure ρ)) :
    WellPosed (densityMeasure ρ) := by
  obtain ⟨P,hP⟩ := h.normalization hd h₂ hm
  exact P.pullback (inv_pos.mpr hm) (hP.wellPosed hd)

end
end Landau.Velocity
