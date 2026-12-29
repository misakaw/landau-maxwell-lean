module
public import Sharp.TriGauss28PosteriorMixedCauchy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix
open scoped Matrix MatrixOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace TriGauss

private theorem inverse_diag_pos {P : Mat} (hP : P.PosDef) (j : Fin 3) :
    0 < (P⁻¹) j j := by
  have hQ : (P⁻¹).PosDef := hP.inv
  have hform := (Matrix.posDef_iff_dotProduct_mulVec).mp hQ
  have he : (Pi.single j (1:ℝ) : Point) ≠ 0 := by
    intro hz
    have hj := congrFun hz j
    simp at hj
  have hquad := hform.2 he
  have hentry : (Pi.single j (1:ℝ) : Point) ⬝ᵥ
      ((P⁻¹) *ᵥ Pi.single j (1:ℝ)) = (P⁻¹) j j := by
    rw [single_dotProduct]
    simp [Matrix.mulVec]
  simpa [hentry] using hquad

/-- The correct hidden-component version of the transverse score Cauchy
estimate for normalized finite Gaussian mixtures. -/
theorem gaussian_component_square_score_bound_207 {n : ℕ}
    (P : Fin n → Mat) (Y : Fin n → Point) (H w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (hw : ∀ i, 0 ≤ w i)
    (hwSum : ∑ i, w i = 1) (j : Fin 3) (L : ℝ) (hL : 0 ≤ L)
    (hH4 : ∑ i, w i*(H i)^4 ≤ 3*L^2)
    (hvar : ∀ i, ((P i)⁻¹) j j ≤ 69/100) :
    (∫ X : Point, AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i _ => (H i)^2) X *
      (AngleMix.posterior w (fun i X => normal (P i) (Y i) X)
        (fun i X => score (P i) (Y i) X j) X)^2) ≤ 3*(69/100)*L := by
  let D : Fin n → Point → ℝ := fun i X => normal (P i) (Y i) X
  have hpositive := gaussian_mixture_density_pos P Y w hP hw hwSum
  have hentry : ∀ i X, 0 ≤ w i*D i X := by
    intro i X
    exact mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le
  have hDcont : ∀ i, Continuous (D i) := fun i =>
    (normal_smooth (P i) (Y i)).continuous
  have hHcont : ∀ i, Continuous (fun X : Point => H i) := fun i => continuous_const
  have hScont : ∀ i, Continuous (fun X : Point => score (P i) (Y i) X j) := by
    intro i
    change Continuous (fun X : Point => ((P i)⁻¹ *ᵥ (X-Y i)) j)
    fun_prop
  have hHcomp : ∀ i, Integrable (fun X : Point => D i X*(H i)^4) volume := by
    intro i
    have hm := (normal_integrable (hP i) (Y i)).const_mul ((H i)^4)
    apply hm.congr
    filter_upwards [] with X
    simp [D, mul_comm]
  have hHnum := integral_numerator_sum w D (fun i _ => (H i)^4) hHcomp
  have hH4I : Integrable (fun X : Point => AngleMix.numerator w D
      (fun i _ => (H i)^4) X) volume := hHnum.1
  have hH4val : (∫ X : Point, AngleMix.numerator w D
      (fun i _ => (H i)^4) X) = ∑ i, w i*(H i)^4 := by
    rw [hHnum.2]
    apply Finset.sum_congr rfl
    intro i hi
    have hmass := normal_integral (hP i) (Y i)
    calc
      w i*(∫ X : Point, D i X*(H i)^4) =
          w i*((H i)^4*(∫ X : Point, D i X)) := by
            congr 1
            rw [show (fun X : Point => D i X*(H i)^4) =
              fun X => (H i)^4*D i X by funext X; ring]
            rw [integral_const_mul]
      _ = w i*(H i)^4 := by simp [D, hmass]
  have hH4bound : (∫ X : Point, AngleMix.numerator w D
      (fun i _ => (H i)^4) X) ≤ 3*L^2 := by rw [hH4val]; exact hH4
  have hScomp : ∀ i, Integrable (fun X : Point => D i X*(score (P i) (Y i) X j)^4)
      volume := by
    intro i
    have hm := score_mean_four (hP i) (Y i) j j j j
    have hmi : Integrable (fun X : Point =>
        (score (P i) (Y i) X j)^4*normal (P i) (Y i) X) volume := by
      apply hm.integrable.congr
      filter_upwards [] with X
      ring
    apply hmi.congr
    filter_upwards [] with X
    simp [D, mul_comm]
  have hSnum := integral_numerator_sum w D
    (fun i X => (score (P i) (Y i) X j)^4) hScomp
  have hS4I : Integrable (fun X : Point => AngleMix.numerator w D
      (fun i X => (score (P i) (Y i) X j)^4) X) volume := hSnum.1
  have hS4bound : (∫ X : Point, AngleMix.numerator w D
      (fun i X => (score (P i) (Y i) X j)^4) X) ≤ 3*(69/100)^2 := by
    rw [hSnum.2]
    calc
      (∑ i, w i*(∫ X : Point, D i X*(score (P i) (Y i) X j)^4)) ≤
          ∑ i, w i*(3*(69/100)^2) := by
            apply Finset.sum_le_sum
            intro i hi
            have hm := score_mean_four (hP i) (Y i) j j j j
            have hval : (∫ X : Point, D i X*(score (P i) (Y i) X j)^4) =
                3*(((P i)⁻¹) j j)^2 := by
              have heq : (fun X : Point => D i X*(score (P i) (Y i) X j)^4) =
                  fun X => (score (P i) (Y i) X j)*(score (P i) (Y i) X j)*
                    (score (P i) (Y i) X j)*(score (P i) (Y i) X j)*D i X := by
                funext X
                dsimp [D]
                ring
              rw [heq]
              calc
                _ = ((P i)⁻¹) j j*((P i)⁻¹) j j +
                      ((P i)⁻¹) j j*((P i)⁻¹) j j +
                      ((P i)⁻¹) j j*((P i)⁻¹) j j := hm.value
                _ = 3*(((P i)⁻¹) j j)^2 := by ring
            rw [hval]
            have hvar0 : 0 ≤ ((P i)⁻¹) j j := (inverse_diag_pos (hP i) j).le
            have hvSq : (((P i)⁻¹) j j)^2 ≤ (69/100)^2 := by nlinarith [hvar0, hvar i]
            have hthree : 3*(((P i)⁻¹) j j)^2 ≤ 3*(69/100)^2 :=
              mul_le_mul_of_nonneg_left hvSq (by norm_num : 0 ≤ (3:ℝ))
            exact mul_le_mul_of_nonneg_left hthree (hw i)
      _ = 3*(69/100)^2 := by
          rw [← Finset.sum_mul, hwSum]
          ring
  have hmain := posterior_component_square_score_bound w D
    (fun i X => H i) (fun i X => score (P i) (Y i) X j)
    (3*L^2) (3*(69/100)^2)
    hentry hpositive hDcont hHcont hScont hH4I hS4I hH4bound hS4bound
  have hs : Real.sqrt ((3*L^2)*(3*(69/100)^2)) = 3*(69/100)*L := by
    calc
      Real.sqrt ((3*L^2)*(3*(69/100)^2)) = Real.sqrt ((3*(69/100)*L)^2) := by
        congr 1
        ring
      _ = 3*(69/100)*L := Real.sqrt_sq (by positivity)
  simpa [D, hs] using hmain

#print axioms gaussian_component_square_score_bound_207

end TriGauss
end
end Landau.Sharp
