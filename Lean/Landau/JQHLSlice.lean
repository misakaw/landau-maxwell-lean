module

public import Landau.SharpDecay

@[expose] public section

/-! Moving between the explicit Lebesgue integrals of the kinetic equation
and the weak equation on measures. The density is only a.e. nonnegative.
The nondimensional factor d m² subtracted in the definition of D is
bounded by F, including at a possibly singular time-zero endpoint. -/

namespace Landau.Velocity.JQHL
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {ρ σ : Space d → ℝ} {f : ℝ → Space d → ℝ}

/-- The admissibility conditions are slice-wise, including at time zero. -/
structure Slice (ρ : Space d → ℝ) : Prop where
  nonnegative : ∀ᵐ v, 0 ≤ ρ v
  mass_fin : Integrable ρ
  second_fin : Integrable (fun v => ρ v * r2 v)

def rep (ρ : Space d → ℝ) (v : Space d) := max (ρ v) 0

theorem Slice.ae (h : Slice ρ) : rep ρ =ᵐ[volume] ρ := by
  filter_upwards [h.nonnegative] with v hv
  exact max_eq_left hv

theorem Slice.representative (h : Slice ρ) : Density (rep ρ) :=
  ⟨h.mass_fin.congr h.ae.symm,fun _ => le_max_right _ _⟩

theorem Slice.integral (h : Slice ρ) (φ : Space d → ℝ) :
    (∫ v, φ v ∂densityMeasure ρ) = ∫ v, ρ v * φ v := by
  rw [← densityMeasure_congr h.ae,h.representative.integral_formula]
  exact integral_congr_ae (h.ae.mul (EventuallyEq.refl _ _))

theorem Slice.mass_eq (h : Slice ρ) : mass (densityMeasure ρ) = ∫ v, ρ v := by
  rw [← densityMeasure_congr h.ae,h.representative.mass_eq,integral_congr_ae h.ae]

theorem Slice.finite (h : Slice ρ) : IsFiniteMeasure (densityMeasure ρ) := by
  rw [← densityMeasure_congr h.ae]
  exact h.representative.finite

theorem Slice.second (h : Slice ρ) : SecondMoments (densityMeasure ρ) := by
  have hr : Integrable r2 (densityMeasure ρ) := by
    rw [← densityMeasure_congr h.ae,h.representative.integrable_iff]
    exact h.second_fin.congr (h.ae.symm.mul (EventuallyEq.refl _ _))
  refine ⟨fun i => (memLp_two_iff_integrable_sq
    (show AEStronglyMeasurable (fun v : Space d => v i) (densityMeasure ρ) from (continuous_apply i).aestronglyMeasurable)).mpr ?_⟩
  apply hr.mono' ((continuous_apply i).pow 2).aestronglyMeasurable
  exact ae_of_all _ fun v => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact Conservation.coordinate_sq_le_r2 v i

theorem Slice.energy_eq (h : Slice ρ) (hd : 2 ≤ d) :
    closedF ρ = closedD ρ + ENNReal.ofReal (d * (∫ v, ρ v)^2) := by
  have h₂ := h.second
  rw [← densityMeasure_congr h.ae] at h₂
  rw [← closedF_congr h.ae,← closedD_congr h.ae,h.representative.F_eq_D_add hd h₂,
    densityMeasure_congr h.ae,h.mass_eq]

def weight (ρ : Space d → ℝ) (p : Space d × Space d) :=
  ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2)

theorem Slice.product (h : Slice ρ) :
    (densityMeasure ρ).prod (densityMeasure ρ) = volume.withDensity (weight ρ) :=
  prod_withDensity₀ h.mass_fin.aemeasurable.ennreal_ofReal h.mass_fin.aemeasurable.ennreal_ofReal

theorem Slice.measWeight (h : Slice ρ) : AEMeasurable (weight ρ) volume :=
  (h.mass_fin.aemeasurable.ennreal_ofReal.comp_fst).mul
    h.mass_fin.aemeasurable.ennreal_ofReal.comp_snd

theorem weight_lt (ρ : Space d → ℝ) : ∀ᵐ p, weight ρ p < ⊤ :=
  ae_of_all _ fun _ => lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

def integrand (ρ φ : Space d → ℝ) (p : Space d × Space d) :=
  ρ p.1 * ρ p.2 * collisionKernel φ p.1 p.2

theorem Slice.ae_weight (h : Slice ρ) (φ : Space d → ℝ) :
    (fun p => (weight ρ p).toReal • collisionKernel φ p.1 p.2) =ᵐ[volume] integrand ρ φ := by
  have hf : ∀ᵐ p : Space d × Space d, 0 ≤ ρ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae h.nonnegative
  have hg : ∀ᵐ p : Space d × Space d, 0 ≤ ρ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae h.nonnegative
  filter_upwards [hf,hg] with p hp hq
  rw [weight,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal hq]
  rfl

theorem Slice.collision_integrable (h : Slice ρ) (φ : Space d → ℝ) :
    Integrable (fun p => collisionKernel φ p.1 p.2)
      ((densityMeasure ρ).prod (densityMeasure ρ)) ↔ Integrable (integrand ρ φ) := by
  rw [h.product,integrable_withDensity_iff_integrable_smul₀' h.measWeight (weight_lt ρ)]
  exact integrable_congr (h.ae_weight φ)

theorem Slice.collision_eq (h : Slice ρ) (φ : Space d → ℝ) :
    collision (densityMeasure ρ) φ = ∫ p, integrand ρ φ p := by
  rw [collision,h.product,integral_withDensity_eq_integral_toReal_smul₀ h.measWeight (weight_lt ρ)]
  exact integral_congr_ae (h.ae_weight φ)

end
end Landau.Velocity.JQHL
