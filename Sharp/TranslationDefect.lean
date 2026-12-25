module
public import Sharp.CoordinateSource

@[expose] public section
namespace Landau.Velocity
open MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {u : Space d → ℝ}

theorem translation_defect_mean [IsProbabilityMeasure (law u)]
    (h : Regular u) (i j : Fin d) :
    Mean (law u) (-(diagonalEnergy u i j))
      (coordinateChannelDefect u i (.inl j)) := by
  have hpt (x : Space d) : coordinateChannelDefect u i (.inl j) x =
      - (D i (D j u) x) ^ 2 := by
    unfold coordinateChannelDefect
    simp only [X, direction, Direction.act]
    rw [D_comm i j x (smooth_D j h.smooth)]
    have hfun : D i (D j u) = D j (D i u) := by
      funext y
      exact D_comm i j y h.smooth
    rw [hfun]
    ring
  have hm := (mean_energy (h.hess i j)).scale (-1)
  refine ⟨?_, ?_⟩
  · exact (hm.integrable.congr (ae_of_all _ fun x => by
      simpa only [neg_one_mul] using (hpt x).symm))
  · calc
      (∫ x, coordinateChannelDefect u i (.inl j) x ∂law u)
          = ∫ x, - (D i (D j u) x) ^ 2 ∂law u :=
              integral_congr_ae (ae_of_all _ hpt)
      _ = - diagonalEnergy u i j := by
        rw [integral_neg]
        simp [diagonalEnergy, energy, bracket, pow_two]

theorem translation_defect_weighted_bound [IsProbabilityMeasure (law u)]
    (h : Regular u) (i : Fin d) (M : Fin d → ℝ)
    (hM : ∀ j, 0 ≤ M j) :
    (∑ j, M j * (-(diagonalEnergy u i j))) ≤
      -M i * (info u i) ^ 2 := by
  have hlower : info u i ^ 2 ≤ diagonalEnergy u i i := by
    simpa [diagonalEnergy] using h.hess_lower i
  have hsum : M i * (info u i) ^ 2 ≤ ∑ j, M j * diagonalEnergy u i j := by
    calc
      M i * (info u i) ^ 2 ≤ M i * diagonalEnergy u i i :=
        mul_le_mul_of_nonneg_left hlower (hM i)
      _ ≤ ∑ j, M j * diagonalEnergy u i j :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun j => M j * diagonalEnergy u i j)
          (fun j hj => mul_nonneg (hM j) (energy_nonneg u (D i (D j u))))
          (Finset.mem_univ i)
  calc
    (∑ j, M j * (-(diagonalEnergy u i j)))
        = -(∑ j, M j * diagonalEnergy u i j) := by
            simp only [mul_neg, Finset.sum_neg_distrib]
    _ ≤ -(M i * (info u i) ^ 2) := neg_le_neg hsum
    _ = -M i * (info u i) ^ 2 := by ring

theorem translation_defect_weighted_mean [IsProbabilityMeasure (law u)]
    (h : Regular u) (i : Fin d) (M : Fin d → ℝ) :
    Mean (law u) (∑ j, M j * (-(diagonalEnergy u i j)))
      (fun x => ∑ j, M j * coordinateChannelDefect u i (.inl j) x) := by
  exact Mean.univ fun j => (translation_defect_mean h i j).scale (M j)

end
end Landau.Velocity
