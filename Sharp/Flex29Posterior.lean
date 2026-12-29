module
public import Sharp.Flex29Moments
public import Sharp.TiltMixed28Bayes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix Filter Topology
open scoped Matrix MatrixOrder ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flex
variable {d : ℕ}

set_option linter.style.haveILetI false
open AngleMix TiltMixed

/-- Integrate a finite-mixture numerator by first integrating each Gaussian
component. -/
theorem integral_numerator_sum {n : ℕ} (w : Fin n → ℝ)
    (R f : Fin n → Space d → ℝ)
    (hf : ∀ i, Integrable (fun X : Space d => R i X * f i X) volume) :
    Integrable (fun X : Space d => AngleMix.numerator w R f X) volume ∧
      (∫ X : Space d, AngleMix.numerator w R f X) =
        ∑ i, w i * (∫ X : Space d, R i X * f i X) := by
  have hi : Integrable (fun X : Space d => ∑ i, w i * (R i X * f i X)) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hf i).const_mul (w i))
  have he : (fun X : Space d => AngleMix.numerator w R f X) =
      fun X => ∑ i, w i * (R i X * f i X) := by
    funext X
    simp only [AngleMix.numerator]
    congr 1
    funext i
    ring
  refine ⟨?_, ?_⟩
  · rw [he]
    exact hi
  · rw [he, integral_finsetSum Finset.univ (fun i _ => (hf i).const_mul (w i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]

/-- The exact fourth-moment cost for one coordinate of a genuine Gaussian
score. -/
theorem axial_cost_mean {P : Mat d} (hP : P.PosDef) (Y : Space d)
    (j : Fin d) (H a : ℝ) :
    Mean volume (a^2 * H^4 + 2*a*H^2*(P⁻¹) j j + 3*((P⁻¹) j j)^2)
      (fun X : Space d =>
        (a*H^2 + (score P Y X j)^2)^2 * normal P Y X) := by
  have h0 : Mean volume 1 (fun X : Space d => normal P Y X) :=
    ⟨normal_integrable hP Y, normal_integral hP Y⟩
  have h2 : Mean volume ((P⁻¹) j j)
      (fun X : Space d => (score P Y X j)^2 * normal P Y X) := by
    simpa [pow_two] using (score_mean_two hP Y j j).congr (fun X => by ring)
  have h4 : Mean volume (3*((P⁻¹) j j)^2)
      (fun X : Space d => (score P Y X j)^4 * normal P Y X) := by
    have h := score_mean_four hP Y j j j j
    have hv : (P⁻¹) j j * (P⁻¹) j j + (P⁻¹) j j * (P⁻¹) j j +
        (P⁻¹) j j * (P⁻¹) j j = 3*((P⁻¹) j j)^2 := by ring
    have hh := h.change_value hv
    exact hh.congr (fun X => by simp [pow_succ])
  have hsum := ((h0.scale (a^2*H^4)).add (h2.scale (2*a*H^2))).add h4
  have hf : (fun X : Space d =>
      a^2*H^4*normal P Y X + 2*a*H^2*((score P Y X j)^2*normal P Y X) +
        (score P Y X j)^4*normal P Y X) =
      (fun X => (a*H^2+(score P Y X j)^2)^2*normal P Y X) := by
    funext X
    ring
  have hv : a^2*H^4*1 + 2*a*H^2*(P⁻¹) j j +
      3*((P⁻¹) j j)^2 =
      a^2*H^4 + 2*a*H^2*(P⁻¹) j j + 3*((P⁻¹) j j)^2 := by ring
  exact (hsum.change_value hv).congr (fun X => congrFun hf X)

/-- The exact mixture integral of the axial square cost, with the Gaussian
component moments evaluated rather than left as formal expectations. -/
theorem gaussian_axial_cost_integral {n : ℕ}
    (P : Fin n → (Mat d)) (Y : Fin n → Space d) (H w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (j : Fin d) (a : ℝ) :
    Integrable
      (fun X : Space d => AngleMix.numerator w
        (fun i X => normal (P i) (Y i) X)
        (fun i X => (a*(H i)^2+(score (P i) (Y i) X j)^2)^2) X) volume ∧
      (∫ X : Space d, AngleMix.numerator w
        (fun i X => normal (P i) (Y i) X)
        (fun i X => (a*(H i)^2+(score (P i) (Y i) X j)^2)^2) X) =
      ∑ i, w i * (a^2*(H i)^4 + 2*a*(H i)^2*((P i)⁻¹) j j +
        3*(((P i)⁻¹) j j)^2) := by
  have hcomp (i : Fin n) : Integrable (fun X : Space d =>
      normal (P i) (Y i) X * (a*(H i)^2+(score (P i) (Y i) X j)^2)^2) volume := by
    have hm := axial_cost_mean (hP i) (Y i) j (H i) a
    apply hm.integrable.congr
    filter_upwards [] with X
    ring
  have hbase := integral_numerator_sum w
    (fun i X => normal (P i) (Y i) X)
    (fun i X => (a*(H i)^2+(score (P i) (Y i) X j)^2)^2) hcomp
  refine ⟨hbase.1, ?_⟩
  rw [hbase.2]
  apply Finset.sum_congr rfl
  intro i hi
  have hm := axial_cost_mean (hP i) (Y i) j (H i) a
  have hv : (∫ X : Space d, normal (P i) (Y i) X *
      (a*(H i)^2+(score (P i) (Y i) X j)^2)^2) =
      (∫ X : Space d, (a*(H i)^2+(score (P i) (Y i) X j)^2)^2 *
        normal (P i) (Y i) X) := by
    apply integral_congr_ae
    filter_upwards [] with X
    ring
  rw [hv, hm.value]

/-- Finite-label axial costs reduce exactly to the score variance and fourth
moment for every Gaussian component. -/
theorem gaussian_axial_cost_value {n : ℕ}
    (P : Fin n → (Mat d)) (Y : Fin n → Space d) (H w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (j : Fin d) (a : ℝ) :
      (∫ X : Space d, AngleMix.numerator w
        (fun i X => normal (P i) (Y i) X)
        (fun i X => (a*(H i)^2+(score (P i) (Y i) X j)^2)^2) X) =
      ∑ i, w i * (a^2*(H i)^4 + 2*a*(H i)^2*((P i)⁻¹) j j +
        3*(((P i)⁻¹) j j)^2) :=
  (gaussian_axial_cost_integral P Y H w hP j a).2

/-- A scalar estimate for the exact Gaussian axial cost. -/
theorem weighted_axial_cost_bound {n : ℕ} {w H v : Fin n → ℝ}
    {L a c : ℝ} (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hH2 : ∑ i, w i*(H i)^2 ≤ L)
    (hH4 : ∑ i, w i*(H i)^4 ≤ 3*L^2)
    (hvar0 : ∀ i, 0 ≤ v i) (hvar : ∀ i, v i ≤ c)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∑ i, w i*(a^2*(H i)^4 + 2*a*(H i)^2*v i + 3*(v i)^2) ≤
      3*a^2*L^2 + 2*a*c*L + 3*c^2 := by
  have hcross : ∑ i, w i*(H i)^2*v i ≤ c*L := by
    calc
      (∑ i, w i*(H i)^2*v i) ≤ ∑ i, w i*(H i)^2*c := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hvar i) (mul_nonneg (hw i) (sq_nonneg _))
      _ = c*(∑ i, w i*(H i)^2) := by
        rw [Finset.mul_sum]
        congr 1
        ext i
        ring
      _ ≤ c*L := mul_le_mul_of_nonneg_left hH2 hc
  have hvarSq : ∑ i, w i*(v i)^2 ≤ c^2 := by
    calc
      (∑ i, w i*(v i)^2) ≤ ∑ i, w i*c^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hvSq : (v i)^2 ≤ c^2 := by nlinarith [hvar0 i, hvar i, hc]
        exact mul_le_mul_of_nonneg_left hvSq (hw i)
      _ = c^2 := by
        calc
          (∑ i, w i*c^2) = (∑ i, w i)*c^2 := by rw [← Finset.sum_mul]
          _ = c^2 := by rw [hwSum]; ring
  have hsplit : (∑ i, w i*(a^2*(H i)^4 + 2*a*(H i)^2*v i + 3*(v i)^2)) =
      a^2*(∑ i, w i*(H i)^4) + 2*a*(∑ i, w i*(H i)^2*v i) +
        3*(∑ i, w i*(v i)^2) := by
    calc
      (∑ i, w i*(a^2*(H i)^4 + 2*a*(H i)^2*v i + 3*(v i)^2)) =
          ∑ i, (a^2*(w i*(H i)^4) + 2*a*(w i*(H i)^2*v i) +
            3*(w i*(v i)^2)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = a^2*(∑ i, w i*(H i)^4) + 2*a*(∑ i, w i*(H i)^2*v i) +
          3*(∑ i, w i*(v i)^2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit]
  have h4 := mul_le_mul_of_nonneg_left hH4 (sq_nonneg a)
  have hcross' := mul_le_mul_of_nonneg_left hcross (show 0 ≤ 2*a by positivity)
  have hvar' := mul_le_mul_of_nonneg_left hvarSq (by norm_num : 0 ≤ (3:ℝ))
  linarith

/-- Continuity of a finite posterior when its positive mixture denominator never
vanishes. -/
theorem posterior_continuous {n : ℕ} {w : Fin n → ℝ}
    {R f : Fin n → Space d → ℝ} (hR : ∀ i, Continuous (R i))
    (hf : ∀ i, Continuous (f i))
    (hpos : ∀ X, 0 < AngleMix.density w R X) :
    Continuous (AngleMix.posterior w R f) := by
  have hden : Continuous (AngleMix.density w R) := by
    unfold AngleMix.density
    exact continuous_finsetSum Finset.univ (fun i _ => continuous_const.mul (hR i))
  have hnum : Continuous (AngleMix.numerator w R f) := by
    unfold AngleMix.numerator
    exact continuous_finsetSum Finset.univ (fun i _ =>
      (continuous_const.mul (hR i)).mul (hf i))
  unfold AngleMix.posterior
  exact hnum.div hden (fun X => (hpos X).ne')

/-- Posterior fluctuation numerators are continuous for a finite mixture of
continuous positive component densities and continuous scores. -/
theorem noise_numerator_continuous {n : ℕ} (w : Fin n → ℝ)
    (R g S : Fin n → Space d → ℝ)
    (hR : ∀ i, Continuous (R i)) (hg : ∀ i, Continuous (g i))
    (hS : ∀ i, Continuous (S i)) (hpos : ∀ X, 0 < AngleMix.density w R X) :
    Continuous (fun X : Space d => AngleMix.numerator w R
      (fun i X => (TiltMixed.noise w R g S i X)^2) X) := by
  have hpostS : Continuous (AngleMix.posterior w R S) := posterior_continuous hR hS hpos
  have hpostGS : Continuous (AngleMix.posterior w R (fun i X => g i X*S i X)) :=
    posterior_continuous hR (fun i => (hg i).mul (hS i)) hpos
  have hnoise (i : Fin n) : Continuous (fun X : Space d => TiltMixed.noise w R g S i X) := by
    unfold TiltMixed.noise TiltMixed.obs
    exact ((hg i).mul hpostS.neg).add hpostGS
  unfold AngleMix.numerator
  exact continuous_finsetSum Finset.univ (fun i _ =>
    (continuous_const.mul (hR i)).mul ((hnoise i).pow 2))

/-- A normalized nonnegative finite mixture of nondegenerate Gaussian
densities is strictly positive at every observation. -/
theorem gaussian_mixture_density_pos {n : ℕ} (P : Fin n → (Mat d))
    (Y : Fin n → Space d) (w : Fin n → ℝ) (hP : ∀ i, (P i).PosDef)
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1) :
    ∀ X, 0 < AngleMix.density w (fun i X => normal (P i) (Y i) X) X := by
  have hweight : ∃ i, 0 < w i := by
    by_contra hn
    have hnonpos : ∀ i, w i ≤ 0 := by
      intro i
      by_contra hi
      exact hn ⟨i, not_le.mp hi⟩
    have hs : (∑ i, w i) ≤ ∑ i, (0:ℝ) :=
      Finset.sum_le_sum fun i hi => hnonpos i
    rw [hwSum] at hs
    norm_num at hs
  intro X
  unfold AngleMix.density
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le
  · obtain ⟨i, hi⟩ := hweight
    exact ⟨i, Finset.mem_univ i,
      mul_pos hi (normal_pos (hP i) (Y i) X)⟩

end Flex
end
end Landau.Sharp
