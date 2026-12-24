module

public import Landau.Results
public import Landau.LinearMixture

@[expose] public section

namespace Landau.Velocity.Escape

open MeasureTheory Filter Topology
open Landau.Velocity.Atom
open scoped ContDiff ENNReal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem blend_limit {d : ℕ} {A : ℕ → Cloud (Fin 3) d}
    {m : ℕ → Fin 3 → Measure (Space d)} {μ : Measure (Space d)}
    (hp : ∀ n i, IsProbabilityMeasure (m n i))
    (hm : ∀ n, m n 0 = μ)
    (h0 : Tendsto (fun n => (A n).p 0) atTop (𝓝 1))
    (h1 : Tendsto (fun n => (A n).p 1) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (A n).p 2) atTop (𝓝 0))
    (φ : BoundedContinuousFunction (Space d) ℝ) :
    Tendsto (fun n => ∫ x, φ x ∂(A n).combine (m n)) atTop
      (𝓝 (∫ x, φ x ∂μ)) := by
  have hInt (n : ℕ) (i : Fin 3) : Integrable (φ : Space d → ℝ) (m n i) := by
    have : IsProbabilityMeasure (m n i) := hp n i
    exact (integrable_const ‖φ‖).mono' φ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => φ.norm_coe_le_norm x)
  have hI (n : ℕ) (i : Fin 3) :
      |∫ x, φ x ∂m n i| ≤ ‖φ‖ := by
    have : IsProbabilityMeasure (m n i) := hp n i
    have hh := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := m n i) (f := (φ : Space d → ℝ))
      (ae_of_all _ fun x => φ.norm_coe_le_norm x)
    simpa [Real.norm_eq_abs] using hh
  let Iμ : ℝ := ∫ x, φ x ∂μ
  have hterm (i : Fin 3) (hi : Tendsto (fun n => (A n).p i) atTop (𝓝 0)) :
      Tendsto (fun n => (A n).p i * ∫ x, φ x ∂m n i) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hv : Tendsto (fun n => ‖(A n).p i‖ * ‖φ‖) atTop (𝓝 0) := by
      simpa using hi.norm.mul_const ‖φ‖
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards with n
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hI n i) (norm_nonneg _)
  have hterm1 := hterm 1 h1
  have hterm2 := hterm 2 h2
  have hbase : Tendsto (fun n => (A n).p 0 * Iμ) atTop (𝓝 Iμ) := by
    simpa [Iμ] using h0.mul_const (∫ x, φ x ∂μ)
  have hsum : Tendsto
      (fun n => (A n).p 0 * Iμ +
        (A n).p 1 * ∫ x, φ x ∂m n 1 + (A n).p 2 * ∫ x, φ x ∂m n 2)
      atTop (𝓝 Iμ) := by
    simpa using hbase.add hterm1 |>.add hterm2
  apply hsum.congr'
  filter_upwards with n
  rw [Cloud.integral_combination (A := A n) (m := m n) (φ := (φ : Space d → ℝ))
    (fun i => hInt n i), Fin.sum_univ_three, hm n]

end
end Landau.Velocity.Escape
