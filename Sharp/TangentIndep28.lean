module
public import Landau.BrownianRealization
@[expose] public section
namespace Landau.Sharp.Tangent
open Landau.Velocity Landau.Velocity.Walk
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} [NeZero d]

/-- Orthogonal finite linear projections of the coordinate Brownian noises are
independent processes. -/
theorem projections_independent (E : Experiment d) (he : E.ContinuousPaths)
    {ι : Type*} [Fintype ι] (u : ι → Axis d → ℝ)
    (ho : ∀ i k, i ≠ k → ∑ a, u i a * u k a = 0) :
    iIndepFun (fun i w t => projection E.brown (u i) t w) E.P := by
  let S : ι → Type := fun _ => NNReal
  have hgauss : IsGaussianProcess
      (fun p : Sigma S =>
        fun w => projection E.brown (u p.1) p.2 w) E.P := by
    apply E.brownVector_gaussianProcess.of_isGaussianProcess
    intro p
    refine ⟨{p.2}, ?_, ?_⟩
    · refine
        { toFun := fun x => ∑ a, u p.1 a * x ⟨p.2, by simp⟩ a
          map_add' := ?_
          map_smul' := ?_
          cont := ?_ }
      · intro x y
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      · intro c x
        simp_rw [Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        simp only [RingHom.id_apply]
        ring
      · fun_prop
    · intro w
      rfl
  have hmeas (i : ι) (t : NNReal) :
      AEMeasurable (fun w => projection E.brown (u i) t w) E.P := by
    apply (Finset.univ.measurable_sum fun a ha => ?_).aemeasurable
    exact measurable_const.mul (E.brown_meas a (t : ℝ))
  have hcov (i k : ι) (hik : i ≠ k) (s t : NNReal) :
      cov[(fun w => projection E.brown (u i) s w),
        (fun w => projection E.brown (u k) t w); E.P] = 0 := by
    have hbrown (a b : Axis d) :
        cov[(fun w => E.brown a (s : ℝ) w), (fun w => E.brown b (t : ℝ) w); E.P] =
          if a = b then min (s : ℝ) (t : ℝ) else 0 := by
      by_cases hab : a = b
      · subst b
        change cov[E.brown a (s : ℝ), E.brown a (t : ℝ); E.P] = _
        simpa using (E.axis_brownian he a).toIsPreBrownianReal.covariance_eval s t
      · simpa [hab] using E.brown_covariance_zero a b hab s t
    calc
      _ = ∑ a, ∑ b, u i a * u k b *
          (if a = b then min (s : ℝ) (t : ℝ) else 0) := by
        rw [show (fun w => projection E.brown (u i) s w) =
            fun w => ∑ a, u i a * E.brown a (s : ℝ) w by rfl]
        rw [show (fun w => projection E.brown (u k) t w) =
            fun w => ∑ b, u k b * E.brown b (t : ℝ) w by rfl]
        have hsum₁ : (fun w => ∑ a, u i a * E.brown a (s : ℝ) w) =
            ∑ a, fun w => u i a * E.brown a (s : ℝ) w := by
          funext w
          simp
        have hsum₂ : (fun w => ∑ b, u k b * E.brown b (t : ℝ) w) =
            ∑ b, fun w => u k b * E.brown b (t : ℝ) w := by
          funext w
          simp
        rw [hsum₁, hsum₂]
        rw [covariance_sum_sum
          (fun a => (E.brown_coord_gaussian a s).memLp_two.const_mul (u i a))
          (fun b => (E.brown_coord_gaussian b t).memLp_two.const_mul (u k b))]
        simp_rw [covariance_const_mul_left, covariance_const_mul_right, hbrown]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = ∑ a, u i a * u k a * min (s : ℝ) (t : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_eq_single a]
        · simp
        · intro b hb hba
          simp [Ne.symm hba]
        · simp
      _ = 0 := by
        rw [← Finset.sum_mul, ho i k hik]
        simp
  exact IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (T := ι) (S := S) hgauss hmeas hcov

#print axioms projections_independent

end
end Landau.Sharp.Tangent
