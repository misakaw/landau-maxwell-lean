module
public import Sharp.AffineTests

@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

variable {d : ℕ}

private theorem gaussian_coord_memLp_four (j : Fin d) :
    MemLp (fun z : Space d => z j) 4 (standardGaussianMeasure d) := by
  let γ := standardGaussianMeasure d
  have hfour : Integrable (fun z : Space d => ‖z j‖ ^ (4:ℕ)) γ := by
    have ht : Integrable (fun z : Space d => z j ^ 4 * gauss (d := d) 1 z) := by
      have h := (((((GaussTerm.normal (d := d) zero_lt_one).coord j).coord j).coord j).coord j).integrable
      exact h.congr (ae_of_all _ fun z => by ring)
    rw [show γ = standardGaussianMeasure d from rfl, standardGaussianMeasure, densityMeasure,
      integrable_withDensity_iff ((smooth_gauss 1).continuous.measurable.ennreal_ofReal)
        (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    exact ht.congr (ae_of_all _ fun z => by
      change z j ^ 4 * gauss (d := d) 1 z =
        ‖z j‖ ^ (4:ℕ) * (ENNReal.ofReal (gauss (d := d) 1 z)).toReal
      rw [ENNReal.toReal_ofReal (gauss_pos z zero_lt_one).le]
      rw [Real.norm_eq_abs]
      have hp : |z j| ^ 4 = z j ^ 4 := by
        rw [← abs_pow]
        exact abs_of_nonneg (by positivity)
      rw [hp]
      )
  have hnorm : MemLp (fun z : Space d => ‖z j‖ ^ (4:ℕ)) 1 γ :=
    memLp_one_iff_integrable.mpr hfour
  have hiff := memLp_norm_rpow_iff (μ := γ) (f := fun z : Space d => z j)
    (p := (4:ℝ≥0∞)) (q := (4:ℝ≥0∞))
    (continuous_apply j).aestronglyMeasurable
    (by norm_num) (by norm_num)
  have hnorm' : MemLp (fun z : Space d => ‖z j‖ ^ ENNReal.toReal (4:ℝ≥0∞))
      ((4:ℝ≥0∞)/(4:ℝ≥0∞)) γ := by
    convert hnorm using 1
    · ext z
      norm_num
    · exact ENNReal.div_self (by norm_num) (by norm_num)
  simpa using hiff.1 hnorm'

private theorem affine_coordinate_memLp_four (m : Space d)
    (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    MemLp (fun z => affineImage m A z i) 4 (standardGaussianMeasure d) := by
  let γ := standardGaussianMeasure d
  haveI : IsProbabilityMeasure γ := by
    change IsProbabilityMeasure (standardGaussianMeasure d)
    exact standardGaussian_isProbability d
  have hconst : MemLp (fun _ : Space d => m i) 4 γ := memLp_const _
  have hlin : MemLp (fun z => ∑ j, A i j * z j) 4 γ :=
    memLp_finsetSum Finset.univ (fun j hj =>
      (gaussian_coord_memLp_four j).const_mul (A i j))
  have hsum : MemLp (fun z => (fun _ : Space d => m i) z +
      (fun z => ∑ j, A i j * z j) z) 4 γ := MemLp.add hconst hlin
  have hcont : Continuous (fun z => affineImage m A z i) := by
    fun_prop [affineImage]
  exact hsum.congr_norm hcont.aestronglyMeasurable (ae_of_all _ fun z => by
    change ‖m i + (∑ j, A i j * z j)‖ = ‖affineImage m A z i‖
    simp [affineImage, Matrix.mulVec, dotProduct])

private theorem affine_score_memLp_four (B : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    MemLp (fun z => ∑ j, B j i * z j) 4 (standardGaussianMeasure d) := by
  let γ := standardGaussianMeasure d
  exact memLp_finsetSum Finset.univ (fun j hj =>
    (gaussian_coord_memLp_four j).const_mul (B j i))

/-- Every affine coordinate score and infinitesimal rotation belongs to L²
under the standard Gaussian density. -/
theorem affine_channels_memLp_two (m : Space d)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    ∀ c : Channel d,
      MemLp (channels (affineImage m A) (fun i z => ∑ j, B j i * z j) c)
        2 (standardGaussianMeasure d) := by
  let γ := standardGaussianMeasure d
  haveI : IsProbabilityMeasure γ := standardGaussian_isProbability d
  have hY (i : Fin d) : MemLp (fun z => affineImage m A z i) 4 γ :=
    affine_coordinate_memLp_four m A i
  have hS (i : Fin d) : MemLp (fun z => ∑ j, B j i * z j) 4 γ :=
    affine_score_memLp_four B i
  intro c
  cases c with
  | inl i =>
      exact (hS i).mono_exponent (by norm_num)
  | inr ij =>
      rcases ij with ⟨i,j⟩
      letI : ENNReal.HolderTriple (4:ℝ≥0∞) 4 2 := ⟨by
        have hv : ((4:ℝ≥0∞)⁻¹ + (4:ℝ≥0∞)⁻¹).toReal = ((2:ℝ≥0∞)⁻¹).toReal := by
          rw [ENNReal.toReal_add (by norm_num) (by norm_num), ENNReal.toReal_inv,
            ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
          norm_num
        rcases (ENNReal.toReal_eq_toReal_iff _ _).mp hv with h | h | h
        · exact h
        · norm_num at h
        · norm_num at h
        ⟩
      have h₁ : MemLp (fun z => affineImage m A z i *
          (∑ k, B k j * z k)) 2 γ := by
        exact (hY i).mul (hS j)
      have h₂ : MemLp (fun z => affineImage m A z j *
          (∑ k, B k i * z k)) 2 γ := by
        exact (hY j).mul (hS i)
      exact h₁.sub h₂

theorem affine_gaussian_weak_scores (m : Space d)
    (A B : Matrix (Fin d) (Fin d) ℝ) (hAB : A * B = 1) :
    WeakScores (standardGaussianMeasure d) (affineImage m A)
      (channels (affineImage m A) (fun i z => ∑ j, B j i * z j)) := by
  haveI : IsProbabilityMeasure (standardGaussianMeasure d) := standardGaussian_isProbability d
  apply coordinate_weak_scores
  · fun_prop [affineImage]
  · exact affine_coordinate_tests m A B hAB
  · exact affine_channels_memLp_two m A B

#print axioms affine_channels_memLp_two
#print axioms affine_gaussian_weak_scores

end
end Landau.Sharp

