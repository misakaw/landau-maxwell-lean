module

public import NewBounds.Truncated

@[expose] public section

namespace Landau.Velocity.Escape
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}

theorem test_limit {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (h : SecondMoments μ) (i : Fin d) :
    Tendsto (fun n => ∫ x, (test i n x)^2 ∂μ) atTop (𝓝 (diagonal μ i)) := by
  have hdom : Integrable (fun x : Space d => (x i)^2) μ :=
    (memLp_two_iff_integrable_sq (h.velocity i).aestronglyMeasurable).mp (h.velocity i)
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖(test i n x)^2‖ ≤ (x i)^2 := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (test i n x))]
    have hd : 1 ≤ denominator i n x := by
      have hq : 0 ≤ (1 / ((n : ℝ) + 1)) * (x i)^2 := by positivity
      unfold denominator
      linarith
    have habs : |test i n x| ≤ |x i| := by
      change |x i / denominator i n x| ≤ |x i|
      rw [abs_div, abs_of_pos (denominator_pos i n x)]
      apply (div_le_iff₀ (denominator_pos i n x)).2
      nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (x i))]
    exact sq_le_sq.mpr habs
  have hpt (x : Space d) :
      Tendsto (fun n => (test i n x)^2) atTop (𝓝 ((x i)^2)) := by
    have hc : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hd : Tendsto (fun n : ℕ => denominator i n x) atTop (𝓝 1) := by
      simpa [denominator] using ((tendsto_const_nhds (x := (1:ℝ))).add (hc.mul_const ((x i)^2)))
    have ht : Tendsto (fun n : ℕ => test i n x) atTop (𝓝 (x i)) := by
      have hv := (tendsto_const_nhds (x := x i)).div hd (by norm_num : (1:ℝ) ≠ 0)
      rw [div_one] at hv
      exact hv
    exact ht.pow 2
  have hlim := tendsto_integral_of_dominated_convergence
    (fun x : Space d => (x i)^2)
    (fun n => ((test_continuous i n).pow 2).aestronglyMeasurable)
    hdom hbound (ae_of_all _ hpt)
  simpa only [Pi.pow_apply, (h.mean_second i).value] using hlim

theorem slope_limit {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (i : Fin d) :
    Tendsto (fun n => ∫ x, slopeTest i n x ∂μ) atTop (𝓝 1) := by
  have hdom : Integrable (fun _ : Space d => (1:ℝ)) μ := integrable_const 1
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖slopeTest i n x‖ ≤ (1:ℝ) := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact slope_bounded i n x
  have hpt (x : Space d) : Tendsto (fun n => slopeTest i n x) atTop (𝓝 1) := by
    have hc : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hq : Tendsto (fun n : ℕ => (1 / ((n:ℝ)+1)) * (x i)^2) atTop (𝓝 0) :=
      by simpa only [zero_mul] using hc.mul_const ((x i)^2)
    have hnum : Tendsto (fun n : ℕ => 1 - (1 / ((n:ℝ)+1))*(x i)^2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hq
    have hden : Tendsto (fun n : ℕ => (1 + (1 / ((n:ℝ)+1))*(x i)^2)^2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).add hq).pow 2
    have heq : (fun n => slopeTest i n x) =
        fun n : ℕ => (1 - (1 / ((n:ℝ)+1))*(x i)^2) /
          (1 + (1 / ((n:ℝ)+1))*(x i)^2)^2 := by
      funext n
      exact slope_formula i n x
    rw [heq]
    have hv := hnum.div hden (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at hv
    exact hv
  have hlim := tendsto_integral_of_dominated_convergence
    (fun _ : Space d => (1:ℝ))
    (fun n => (slope_continuous i n).aestronglyMeasurable)
    hdom hbound (ae_of_all _ hpt)
  simpa using hlim

end
end Landau.Velocity.Escape
