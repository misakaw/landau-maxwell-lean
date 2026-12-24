module

public import Landau.BallAverage
public import Landau.MeasureCoordinates

@[expose] public section

/-! A single Borel density chosen simultaneously at every time when
the measure is absolutely continuous with respect to velocity volume. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Metric

def resolution (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def ballDensity (ν : Curve d) (t : ℝ) (x : Space d) : ℝ :=
  (liminf (fun n => ν (max 0 t) (closedBall x (resolution n)) /
    volume (closedBall (0 : Space d) (resolution n))) atTop).toReal

theorem Weak.measurable_density (h : Weak ν) : Measurable (Function.uncurry (ballDensity ν)) := by
  apply Measurable.ennreal_toReal
  apply Measurable.liminf
  intro n
  exact (BallAverage.ball_meas h (resolution n)).div_const _

theorem Weak.ballDensity_ae (h : Weak ν) (ht : 0 ≤ t) :
    ballDensity ν t =ᵐ[volume] canonicalDensity (ν t) := by
  have _ := h.finite t ht
  have hl : Tendsto resolution atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall (fun n =>
      show (0:ℝ) < 1/((n:ℝ)+1) by positivity)⟩
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (ν t) volume] with x hx
  simp_rw [volume.addHaar_closedBall_center x] at hx
  rw [ballDensity,max_eq_right ht,canonicalDensity]
  exact congrArg ENNReal.toReal (hx.comp hl).liminf_eq

theorem Weak.ballDensity_of_eq (h : Weak ν) (ht : 0 ≤ t) {ρ : Space d → ℝ}
    (hf : Density ρ) (he : ν t = densityMeasure ρ) :
    Density (ballDensity ν t) ∧ ν t = densityMeasure (ballDensity ν t) ∧ ballDensity ν t =ᵐ[volume] ρ := by
  have hu := (h.ballDensity_ae ht).trans (hf.canonical_ae he)
  exact ⟨⟨hf.integrable.congr hu.symm,fun _ => ENNReal.toReal_nonneg⟩,
    he.trans (densityMeasure_congr hu.symm),hu⟩

theorem Weak.regular_joint (h : Weak ν) (hS : StaticEstimate d) (h₀ : Normalized (ν 0)) :
    Measurable (Function.uncurry (ballDensity ν)) ∧
      ∀ t, 0 < t → Density (ballDensity ν t) ∧ ν t = densityMeasure (ballDensity ν t) ∧
        closedD (ballDensity ν t) ≤ ENNReal.ofReal (128*d / (Real.exp (2*t)-1)) ∧
        closedD (ballDensity ν t) ≠ ⊤ := by
  refine ⟨h.measurable_density,?_⟩
  intro t ht
  obtain ⟨hf,he,hc,htop⟩ := h.regular_normalized hS h₀ ht
  obtain ⟨hg,he',ha⟩ := h.ballDensity_of_eq ht.le hf he
  rw [closedD_congr ha]
  exact ⟨hg,he',hc,htop⟩

end
end Landau.Velocity
