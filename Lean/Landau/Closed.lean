module

public import Landau.MeanCollision
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-!
# Closed production for an arbitrary nonnegative density

The admissible gradients are exactly the locally integrable distributional
gradients of the square root. The energy uses the two-particle matrix A,
before centering, diagonalization or convolution. The infimum over the
empty set and divergent integrals take value infinity.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} (ρ : Space d → ℝ)

def densityMeasure := (volume : Measure (Space d)).withDensity (fun x => ENNReal.ofReal (ρ x))

structure Density (ρ : Space d → ℝ) : Prop where
  integrable : Integrable ρ
  nonneg : ∀ x, 0 ≤ ρ x

def sqrtDensity (x : Space d) := Real.sqrt (ρ x)

abbrev VectorField (d : ℕ) := Space d → Space d

structure WeakGradient (u : Space d → ℝ) (G : VectorField d) : Prop where
  locally : ∀ i, LocallyIntegrable (fun x => G x i) volume
  parts : ∀ (i : Fin d) (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, G x i * φ x) = -∫ x, u x * D i φ x

def tensorForm (z a : Space d) := ∑ i, ∑ j, tensor z i j * (a i * a j)

def gradientCost (μ : Measure (Space d)) (G : VectorField d) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (tensorForm (x-y) (G x)) ∂μ

def closedF : ℝ≥0∞ :=
  4 * ⨅ (G : VectorField d) (_ : WeakGradient (sqrtDensity ρ) G),
    gradientCost (densityMeasure ρ) G

def closedD : ℝ≥0∞ :=
  closedF ρ - ENNReal.ofReal (d * (mass (densityMeasure ρ))^2)

variable {ρ} {u : Space d → ℝ} {G H : VectorField d}

theorem Density.sqrt_mem (h : Density ρ) : MemLp (sqrtDensity ρ) 2 volume := by
  refine (memLp_two_iff_integrable_sq h.integrable.aemeasurable.sqrt.aestronglyMeasurable).mpr ?_
  exact h.integrable.congr (ae_of_all _ fun x => (Real.sq_sqrt (h.nonneg x)).symm)

theorem Density.mass_eq (h : Density ρ) : mass (densityMeasure ρ) = ∫ x, ρ x := by
  unfold mass Measure.real densityMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg h.nonneg)]

theorem Density.finite (h : Density ρ) : IsFiniteMeasure (densityMeasure ρ) := by
  constructor
  unfold densityMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.nonneg)]
  exact ENNReal.ofReal_lt_top

theorem density_ac (ρ : Space d → ℝ) : densityMeasure ρ ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem WeakGradient.unique (h : WeakGradient u G) (k : WeakGradient u H) : G =ᵐ[volume] H := by
  have he (i : Fin d) : (fun x => G x i) =ᵐ[volume] (fun x => H x i) := by
    refine ae_eq_of_integral_contDiff_smul_eq (h.locally i) (k.locally i) ?_
    intro φ hφ hc
    simp only [smul_eq_mul,mul_comm (φ _)]
    rw [h.parts i φ hφ hc,k.parts i φ hφ hc]
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact funext hx

theorem gradientCost_congr (μ : Measure (Space d)) (he : G =ᵐ[volume] H) :
    gradientCost μ G = gradientCost μ H := by
  exact lintegral_congr_ae (he.mono fun x hx => by simp only [hx])

theorem WeakGradient.closedF_eq (h : WeakGradient (sqrtDensity ρ) G) :
    closedF ρ = 4 * gradientCost (densityMeasure ρ) G := by
  unfold closedF
  congr 1
  exact le_antisymm (iInf_le_of_le G (iInf_le _ h)) (le_iInf fun H => le_iInf fun k =>
    (gradientCost_congr _ (h.unique k)).le)

theorem closedF_of_no_gradient (h : ¬∃ G, WeakGradient (sqrtDensity ρ) G) : closedF ρ = ⊤ := by
  have hn (G : VectorField d) : IsEmpty (WeakGradient (sqrtDensity ρ) G) :=
    ⟨fun hg => h ⟨G,hg⟩⟩
  simp [closedF]

end
end Landau.Velocity
