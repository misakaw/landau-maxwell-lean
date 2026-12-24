module

public import NewBounds.TestBound
public import NewBounds.TruncatedLimit

@[expose] public section

namespace Landau.Velocity.Escape

open MeasureTheory Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℕ} {μ : Measure (Space d)} {t : ℝ}

/-- The weights belong to the approximants. Passing to a weak limit
does not identify them with the diffusivity of the limiting measure. -/
theorem relaxed {V : ℕ → Curve d} {M : Fin d → ℝ} (h : ∀ n, MomentFlow (V n))
    (ht : 0 < t) (hm : ∀ n, diffusivity (V n t) = M)
    (hw : ∀ φ : BoundedContinuousFunction (Space d) ℝ,
      Tendsto (fun n => ∫ x, φ x ∂V n t) atTop (𝓝 (∫ x, φ x ∂μ)))
    {φ : Fin d → BoundedContinuousFunction (Space d) ℝ} (hp : Tests φ) :
    (∑ i, M i * ∫ x, φ i x ∂μ) ≤ (JQHL.supremum d t).toReal + d := by
  apply le_of_tendsto (tendsto_finsetSum Finset.univ fun i _ =>
    (hw (φ i)).const_mul (M i))
  refine Eventually.of_forall fun n => ?_
  have hu := weak_bound (h n) ht hp
  rw [hm n] at hu
  exact hu

private theorem sqBound (i : Fin d) (n : ℕ) (x : Space d) :
    ‖(test i n x)^2‖ ≤ (test_bounded i n).choose ^ 2 := by
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((test_bounded i n).choose_spec x) _

private def clipped (i : Fin d) (n : ℕ) (z : ℝ) :
    BoundedContinuousFunction (Space d) ℝ :=
  .ofNormedAddCommGroup (fun x => 2*z*slopeTest i n x - z^2*(test i n x)^2)
    ((continuous_const.mul (slope_continuous i n)).sub
      (continuous_const.mul ((test_continuous i n).pow 2)))
    (‖2*z‖*1 + ‖z^2‖*(test_bounded i n).choose ^ 2) (by
      intro x
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul (z^2)]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact slope_bounded i n x)
          (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (sqBound i n x) (norm_nonneg _)))

private theorem clipped_integral [IsProbabilityMeasure μ] (i : Fin d) (n : ℕ) (z : ℝ) :
    (∫ x, clipped i n z x ∂μ) =
    2*z*(∫ x, slopeTest i n x ∂μ) - z^2*(∫ x, (test i n x)^2 ∂μ) := by
  have ha : Integrable (slopeTest i n) μ :=
    Integrable.of_bound (slope_continuous i n).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact slope_bounded i n x)
  have hb : Integrable (fun x => (test i n x)^2) μ :=
    Integrable.of_bound ((test_continuous i n).pow 2).aestronglyMeasurable _
      (ae_of_all _ (sqBound i n))
  change (∫ x, 2*z*slopeTest i n x - z^2*(test i n x)^2 ∂μ) = _
  rw [integral_sub (ha.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul]

private theorem clipped_test (z : Fin d → ℝ) (n : ℕ) :
    Tests (fun i => clipped i n (z i)) := by
  intro u hu h i
  rw [clipped_integral]
  exact variational h i n (z i)

/-- Test with bounded functions first. Only after passing to the weak limit
do we recover the optimal linear tests, one for each coordinate. -/
theorem cramer [IsProbabilityMeasure μ] (hμ : SecondMoments μ)
    (hp : ∀ i, 0 < diagonal μ i) {M : Fin d → ℝ}
    (ha : ∀ φ : Fin d → BoundedContinuousFunction (Space d) ℝ, Tests φ →
      (∑ i, M i * ∫ x, φ i x ∂μ) ≤ (JQHL.supremum d t).toReal + d) :
    (∑ i, M i / diagonal μ i) ≤ (JQHL.supremum d t).toReal + d := by
  let z := fun i => 1 / diagonal μ i
  have hl (i : Fin d) :
      Tendsto (fun n => M i * ∫ x, clipped i n (z i) x ∂μ)
        atTop (𝓝 (M i / diagonal μ i)) := by
    simp_rw [clipped_integral]
    have hv := (((slope_limit (μ := μ) i).const_mul (2*z i)).sub
      ((test_limit hμ i).const_mul ((z i)^2))).const_mul (M i)
    have heq : M i * (2*z i*1 - (z i)^2 * diagonal μ i) = M i / diagonal μ i := by
      dsimp [z]
      field_simp [(hp i).ne']
      ring
    rw [heq] at hv
    exact hv
  exact le_of_tendsto (tendsto_finsetSum Finset.univ fun i _ => hl i)
    (Eventually.of_forall fun n => ha _ (clipped_test z n))

end
end Landau.Velocity.Escape
