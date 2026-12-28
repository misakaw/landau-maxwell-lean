module
public import Sharp.TriGauss28Moments
public import Sharp.TiltMixed28Bayes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace TriGauss

open AngleMix TiltMixed

/-- Integrate a finite-mixture numerator by first integrating each Gaussian
component. -/
theorem integral_numerator_sum {n : ℕ} (w : Fin n → ℝ)
    (R f : Fin n → Point → ℝ)
    (hf : ∀ i, Integrable (fun X : Point => R i X * f i X) volume) :
    Integrable (fun X : Point => AngleMix.numerator w R f X) volume ∧
      (∫ X : Point, AngleMix.numerator w R f X) =
        ∑ i, w i * (∫ X : Point, R i X * f i X) := by
  have hi : Integrable (fun X : Point => ∑ i, w i * (R i X * f i X)) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hf i).const_mul (w i))
  have he : (fun X : Point => AngleMix.numerator w R f X) =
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
theorem axial_cost_mean {P : Mat} (hP : P.PosDef) (Y : Point)
    (j : Fin 3) (H a : ℝ) :
    Mean volume (a^2 * H^4 + 2*a*H^2*(P⁻¹) j j + 3*((P⁻¹) j j)^2)
      (fun X : Point =>
        (a*H^2 + (score P Y X j)^2)^2 * normal P Y X) := by
  have h0 : Mean volume 1 (fun X : Point => normal P Y X) :=
    ⟨normal_integrable hP Y, normal_integral hP Y⟩
  have h2 : Mean volume ((P⁻¹) j j)
      (fun X : Point => (score P Y X j)^2 * normal P Y X) := by
    simpa [pow_two] using (score_mean_two hP Y j j).congr (fun X => by ring)
  have h4 : Mean volume (3*((P⁻¹) j j)^2)
      (fun X : Point => (score P Y X j)^4 * normal P Y X) := by
    have h := score_mean_four hP Y j j j j
    have hv : (P⁻¹) j j * (P⁻¹) j j + (P⁻¹) j j * (P⁻¹) j j +
        (P⁻¹) j j * (P⁻¹) j j = 3*((P⁻¹) j j)^2 := by ring
    have hh := h.change_value hv
    exact hh.congr (fun X => by simp [pow_succ])
  have hsum := ((h0.scale (a^2*H^4)).add (h2.scale (2*a*H^2))).add h4
  have hf : (fun X : Point =>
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
    (P : Fin n → Mat) (Y : Fin n → Point) (H w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (j : Fin 3) (a : ℝ) :
    Integrable
      (fun X : Point => AngleMix.numerator w
        (fun i X => normal (P i) (Y i) X)
        (fun i X => (a*(H i)^2+(score (P i) (Y i) X j)^2)^2) X) volume ∧
      (∫ X : Point, AngleMix.numerator w
        (fun i X => normal (P i) (Y i) X)
        (fun i X => (a*(H i)^2+(score (P i) (Y i) X j)^2)^2) X) =
      ∑ i, w i * (a^2*(H i)^4 + 2*a*(H i)^2*((P i)⁻¹) j j +
        3*(((P i)⁻¹) j j)^2) := by
  have hcomp (i : Fin n) : Integrable (fun X : Point =>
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
  have hv : (∫ X : Point, normal (P i) (Y i) X *
      (a*(H i)^2+(score (P i) (Y i) X j)^2)^2) =
      (∫ X : Point, (a*(H i)^2+(score (P i) (Y i) X j)^2)^2 *
        normal (P i) (Y i) X) := by
    apply integral_congr_ae
    filter_upwards [] with X
    ring
  rw [hv, hm.value]

/-- Finite-label axial costs reduce exactly to the score variance and fourth
moment for every Gaussian component. -/
theorem gaussian_axial_cost_value {n : ℕ}
    (P : Fin n → Mat) (Y : Fin n → Point) (H w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (j : Fin 3) (a : ℝ) :
      (∫ X : Point, AngleMix.numerator w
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
    {R f : Fin n → Point → ℝ} (hR : ∀ i, Continuous (R i))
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
    (R g S : Fin n → Point → ℝ)
    (hR : ∀ i, Continuous (R i)) (hg : ∀ i, Continuous (g i))
    (hS : ∀ i, Continuous (S i)) (hpos : ∀ X, 0 < AngleMix.density w R X) :
    Continuous (fun X : Point => AngleMix.numerator w R
      (fun i X => (TiltMixed.noise w R g S i X)^2) X) := by
  have hpostS : Continuous (AngleMix.posterior w R S) := posterior_continuous hR hS hpos
  have hpostGS : Continuous (AngleMix.posterior w R (fun i X => g i X*S i X)) :=
    posterior_continuous hR (fun i => (hg i).mul (hS i)) hpos
  have hnoise (i : Fin n) : Continuous (fun X : Point => TiltMixed.noise w R g S i X) := by
    unfold TiltMixed.noise TiltMixed.obs
    exact ((hg i).mul hpostS.neg).add hpostGS
  unfold AngleMix.numerator
  exact continuous_finsetSum Finset.univ (fun i _ =>
    (continuous_const.mul (hR i)).mul ((hnoise i).pow 2))

/-- A normalized nonnegative finite mixture of nondegenerate Gaussian
densities is strictly positive at every observation. -/
theorem gaussian_mixture_density_pos {n : ℕ} (P : Fin n → Mat)
    (Y : Fin n → Point) (w : Fin n → ℝ) (hP : ∀ i, (P i).PosDef)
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

/-- A posterior average obeys the fourth-moment Jensen inequality for every
finite Bayes law. -/
theorem posterior_fourth {n : ℕ} {w : Fin n → ℝ}
    {R f : Fin n → Point → ℝ} {X : Point}
    (h : TiltMixed.Positive w R X) :
    (AngleMix.posterior w R f X)^4 ≤
      AngleMix.posterior w R (fun i x => (f i x)^4) X := by
  have hlp : MemLp (fun i : Fin n => (f i X)^2) 2 (TiltMixed.bayes w R X) := by
    unfold TiltMixed.bayes
    exact TiltMixed.discrete_lp _ _
  have hlp1 : MemLp (fun i : Fin n => f i X) 2 (TiltMixed.bayes w R X) := by
    unfold TiltMixed.bayes
    exact TiltMixed.discrete_lp _ _
  letI : IsProbabilityMeasure (TiltMixed.bayes w R X) := h.prob
  have hj1 := TiltMixed.jensen (fun i : Fin n => f i X) hlp1
  have hj2 := TiltMixed.jensen (fun i : Fin n => (f i X)^2) hlp
  have hj4 : (∫ i, (f i X)^2 ∂TiltMixed.bayes w R X)^2 ≤
      ∫ i, (f i X)^4 ∂TiltMixed.bayes w R X := by
    calc
      (∫ i, (f i X)^2 ∂TiltMixed.bayes w R X)^2 ≤
          ∫ i, ((f i X)^2)^2 ∂TiltMixed.bayes w R X := hj2
      _ = ∫ i, (f i X)^4 ∂TiltMixed.bayes w R X := by
        apply integral_congr_ae
        filter_upwards [] with i
        ring
  calc
    (AngleMix.posterior w R f X)^4 =
        (∫ i, f i X ∂TiltMixed.bayes w R X)^4 := by
          rw [← h.expect (fun i x => f i x)]
    _ ≤ (∫ i, (f i X)^2 ∂TiltMixed.bayes w R X)^2 := by
          have hp : (∫ i, f i X ∂TiltMixed.bayes w R X)^2 ≤
              ∫ i, (f i X)^2 ∂TiltMixed.bayes w R X := hj1
          have hpow := pow_le_pow_left₀
            (sq_nonneg (∫ i, f i X ∂TiltMixed.bayes w R X)) hp 2
          calc
            (∫ i, f i X ∂TiltMixed.bayes w R X)^4 =
                ((∫ i, f i X ∂TiltMixed.bayes w R X)^2)^2 := by ring
            _ ≤ (∫ i, (f i X)^2 ∂TiltMixed.bayes w R X)^2 := hpow
    _ ≤ ∫ i, (f i X)^4 ∂TiltMixed.bayes w R X := hj4
    _ = AngleMix.posterior w R (fun i x => (f i x)^4) X :=
      h.expect (fun i x => (f i x)^4)

/-- Posterior means multiplied together are controlled by the fourth moments
of the hidden variables. This is the integrated Young/Jensen estimate used for
the `tilde H * p` term. -/
theorem posterior_product_square_bound {n : ℕ} (w : Fin n → ℝ)
    (R H S : Fin n → Point → ℝ) (alpha : ℝ)
    (hentry : ∀ i X, 0 ≤ w i*R i X)
    (hpositive : ∀ X, 0 < AngleMix.density w R X)
    (hR : ∀ i, Continuous (R i)) (hH : ∀ i, Continuous (H i))
    (hS : ∀ i, Continuous (S i)) (halpha : 0 < alpha)
    (hH4 : Integrable (fun X : Point => AngleMix.numerator w R
      (fun i X => (H i X)^4) X) volume)
    (hS4 : Integrable (fun X : Point => AngleMix.numerator w R
      (fun i X => (S i X)^4) X) volume) :
    2*alpha*(∫ X : Point, AngleMix.density w R X *
      (AngleMix.posterior w R H X)^2*(AngleMix.posterior w R S X)^2) ≤
      alpha^2*(∫ X : Point, AngleMix.numerator w R (fun i X => (H i X)^4) X) +
        (∫ X : Point, AngleMix.numerator w R (fun i X => (S i X)^4) X) := by
  have hpos : ∀ X, TiltMixed.Positive w R X := by
    intro X
    refine ⟨?_, hpositive X⟩
    intro i
    exact hentry i X
  have hden : Continuous (AngleMix.density w R) := by
    unfold AngleMix.density
    exact continuous_finsetSum Finset.univ (fun i _ => continuous_const.mul (hR i))
  have hpH : Continuous (AngleMix.posterior w R H) := posterior_continuous hR hH hpositive
  have hpS : Continuous (AngleMix.posterior w R S) := posterior_continuous hR hS hpositive
  let F : Point → ℝ := fun X => AngleMix.density w R X *
    (AngleMix.posterior w R H X)^2*(AngleMix.posterior w R S X)^2
  let A : Point → ℝ := fun X => AngleMix.numerator w R (fun i X => (H i X)^4) X
  let B : Point → ℝ := fun X => AngleMix.numerator w R (fun i X => (S i X)^4) X
  have hcontF : Continuous F := by
    dsimp [F]
    exact (hden.mul (hpH.pow 2)).mul (hpS.pow 2)
  have hG : Integrable (fun X : Point => alpha^2*A X+B X) volume := by
    exact (hH4.const_mul (alpha^2)).add hS4
  have hF : Integrable F volume := by
    have hdom : Integrable (fun X : Point => (1/(2*alpha))*(alpha^2*A X+B X)) volume :=
      hG.const_mul (1/(2*alpha))
    apply hdom.mono' hcontF.aestronglyMeasurable
    filter_upwards [] with X
    have hP4 := posterior_fourth (hpos X) (f := H)
    have hS4' := posterior_fourth (hpos X) (f := S)
    have hnumH : AngleMix.density w R X*(AngleMix.posterior w R H X)^4 ≤ A X := by
      calc
        AngleMix.density w R X*(AngleMix.posterior w R H X)^4 ≤
            AngleMix.density w R X *
              AngleMix.posterior w R (fun i x => (H i x)^4) X :=
                mul_le_mul_of_nonneg_left hP4 (le_of_lt (hpositive X))
        _ = A X := by
          have hn := (hpos X).numerator_eq (fun i x => (H i x)^4)
          rw [(hpos X).expect (fun i x => (H i x)^4)] at hn
          dsimp [A]
          exact hn.symm
    have hnumS : AngleMix.density w R X*(AngleMix.posterior w R S X)^4 ≤ B X := by
      calc
        AngleMix.density w R X*(AngleMix.posterior w R S X)^4 ≤
            AngleMix.density w R X *
              AngleMix.posterior w R (fun i x => (S i x)^4) X :=
                mul_le_mul_of_nonneg_left hS4' (le_of_lt (hpositive X))
        _ = B X := by
          have hn := (hpos X).numerator_eq (fun i x => (S i x)^4)
          rw [(hpos X).expect (fun i x => (S i x)^4)] at hn
          dsimp [B]
          exact hn.symm
    have hYoung : 2*alpha*(AngleMix.posterior w R H X)^2*
        (AngleMix.posterior w R S X)^2 ≤
        alpha^2*(AngleMix.posterior w R H X)^4+(AngleMix.posterior w R S X)^4 := by
      have hsq := sq_nonneg
        (alpha*(AngleMix.posterior w R H X)^2-(AngleMix.posterior w R S X)^2)
      nlinarith
    have hpoint : 2*alpha*F X ≤ alpha^2*A X+B X := by
      have hmul := mul_le_mul_of_nonneg_left hYoung (le_of_lt (hpositive X))
      have hmulH0 := mul_le_mul_of_nonneg_left hP4 (le_of_lt (hpositive X))
      have hmulH := mul_le_mul_of_nonneg_left hmulH0 (sq_nonneg alpha)
      have hmulS := mul_le_mul_of_nonneg_left hS4' (le_of_lt (hpositive X))
      nlinarith [hmul, hmulH, hmulS, hnumH, hnumS]
    have hFnonneg : 0 ≤ F X := by
      dsimp [F]
      exact mul_nonneg
        (mul_nonneg (le_of_lt (hpositive X))
          (sq_nonneg (AngleMix.posterior w R H X)))
        (sq_nonneg (AngleMix.posterior w R S X))
    have hle : F X ≤ (1/(2*alpha))*(alpha^2*A X+B X) := by
      calc
        F X ≤ (alpha^2*A X+B X)/(2*alpha) :=
          (le_div_iff₀ (by positivity : 0 < 2*alpha)).2 (by
            calc
              F X*(2*alpha) = 2*alpha*F X := by ring
              _ ≤ alpha^2*A X+B X := hpoint)
        _ = (1/(2*alpha))*(alpha^2*A X+B X) := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg hFnonneg]
    exact hle
  calc
    2*alpha*(∫ X : Point, F X) = ∫ X : Point, 2*alpha*F X := by rw [integral_const_mul]
    _ ≤ ∫ X : Point, alpha^2*A X+B X := by
      apply integral_mono_ae (hF.const_mul (2*alpha)) hG
      filter_upwards [] with X
      have hP4 := posterior_fourth (hpos X) (f := H)
      have hS4' := posterior_fourth (hpos X) (f := S)
      have hnumH : AngleMix.density w R X*(AngleMix.posterior w R H X)^4 ≤ A X := by
        calc
          AngleMix.density w R X*(AngleMix.posterior w R H X)^4 ≤
              AngleMix.density w R X *
                AngleMix.posterior w R (fun i x => (H i x)^4) X :=
                  mul_le_mul_of_nonneg_left hP4 (le_of_lt (hpositive X))
          _ = A X := by
            have hn := (hpos X).numerator_eq (fun i x => (H i x)^4)
            rw [(hpos X).expect (fun i x => (H i x)^4)] at hn
            dsimp [A]
            exact hn.symm
      have hnumS : AngleMix.density w R X*(AngleMix.posterior w R S X)^4 ≤ B X := by
        calc
          AngleMix.density w R X*(AngleMix.posterior w R S X)^4 ≤
              AngleMix.density w R X *
                AngleMix.posterior w R (fun i x => (S i x)^4) X :=
                  mul_le_mul_of_nonneg_left hS4' (le_of_lt (hpositive X))
          _ = B X := by
            have hn := (hpos X).numerator_eq (fun i x => (S i x)^4)
            rw [(hpos X).expect (fun i x => (S i x)^4)] at hn
            dsimp [B]
            exact hn.symm
      have hYoung : 2*alpha*(AngleMix.posterior w R H X)^2*
          (AngleMix.posterior w R S X)^2 ≤
          alpha^2*(AngleMix.posterior w R H X)^4+(AngleMix.posterior w R S X)^4 := by
        have hsq := sq_nonneg
          (alpha*(AngleMix.posterior w R H X)^2-(AngleMix.posterior w R S X)^2)
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hYoung (le_of_lt (hpositive X))
      have hmulH0 := mul_le_mul_of_nonneg_left hP4 (le_of_lt (hpositive X))
      have hmulH := mul_le_mul_of_nonneg_left hmulH0 (sq_nonneg alpha)
      have hmulS := mul_le_mul_of_nonneg_left hS4' (le_of_lt (hpositive X))
      dsimp [F]
      nlinarith [hmul, hmulH, hmulS, hnumH, hnumS]
    _ = alpha^2*(∫ X : Point, A X)+(∫ X : Point, B X) := by
      rw [integral_add (hH4.const_mul (alpha^2)) hS4, integral_const_mul]

/-- Actual finite Gaussian-mixture version of the `tilde H * p` estimate.
The output constant is `3 * 0.69 = 2.07`. -/
theorem gaussian_tilde_score_bound {n : ℕ}
    (P : Fin n → Mat) (Y : Fin n → Point) (H w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (j : Fin 3) (L : ℝ) (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hH4 : ∑ i, w i*(H i)^4 ≤ 3*L^2)
    (hvar0 : ∀ i, 0 ≤ ((P i)⁻¹) j j)
    (hvar : ∀ i, ((P i)⁻¹) j j ≤ 69/100) :
    (∫ X : Point, AngleMix.density w (fun i X => normal (P i) (Y i) X) X *
      (AngleMix.posterior w (fun i X => normal (P i) (Y i) X)
        (fun i _ => H i) X)^2 *
      (AngleMix.posterior w (fun i X => normal (P i) (Y i) X)
        (fun i X => score (P i) (Y i) X j) X)^2) ≤ (207/100)*L := by
  let R : Fin n → Point → ℝ := fun i X => normal (P i) (Y i) X
  let Hf : Fin n → Point → ℝ := fun i _ => H i
  let Sf : Fin n → Point → ℝ := fun i X => score (P i) (Y i) X j
  let c : ℝ := 69/100
  let alpha : ℝ := c/L
  have halpha : 0 < alpha := by dsimp [alpha, c]; positivity
  have hpositive := gaussian_mixture_density_pos P Y w hP hw hwSum
  have hentry : ∀ i X, 0 ≤ w i*R i X := by
    intro i X
    exact mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le
  have hR : ∀ i, Continuous (R i) := fun i => (normal_smooth (P i) (Y i)).continuous
  have hHc : ∀ i, Continuous (Hf i) := fun i => continuous_const
  have hSc : ∀ i, Continuous (Sf i) := by
    intro i
    change Continuous (fun X : Point => ((P i)⁻¹ *ᵥ (X - Y i)) j)
    fun_prop
  have hH4I : Integrable (fun X : Point => AngleMix.numerator w R
      (fun i X => (Hf i X)^4) X) volume := by
    have hcomp (i : Fin n) : Integrable (fun X : Point => R i X*(Hf i X)^4) volume := by
      have h := (normal_integrable (hP i) (Y i)).const_mul ((H i)^4)
      apply h.congr
      filter_upwards [] with X
      simp [R, Hf, mul_comm]
    exact (integral_numerator_sum w R (fun i X => (Hf i X)^4) hcomp).1
  have hH4V : (∫ X : Point, AngleMix.numerator w R
      (fun i X => (Hf i X)^4) X) = ∑ i, w i*(H i)^4 := by
    have hcomp (i : Fin n) : Integrable (fun X : Point => R i X*(Hf i X)^4) volume := by
      have h := (normal_integrable (hP i) (Y i)).const_mul ((H i)^4)
      apply h.congr
      filter_upwards [] with X
      simp [R, Hf, mul_comm]
    have hbase := integral_numerator_sum w R (fun i X => (Hf i X)^4) hcomp
    rw [hbase.2]
    apply Finset.sum_congr rfl
    intro i hi
    have hv : (∫ X : Point, R i X*(Hf i X)^4) = (H i)^4 := by
      calc
        (∫ X : Point, R i X*(Hf i X)^4) = (H i)^4*(∫ X : Point, R i X) := by
          rw [show (fun X : Point => R i X*(Hf i X)^4) =
            fun X => (H i)^4*R i X by funext X; simp [R,Hf,mul_comm]]
          rw [integral_const_mul]
        _ = (H i)^4 := by simp [R, normal_integral (hP i) (Y i)]
    exact congrArg (fun q : ℝ => w i*q) hv
  have hS4rawI := (gaussian_axial_cost_integral P Y H w hP j 0).1
  have hS4I : Integrable (fun X : Point => AngleMix.numerator w R
      (fun i X => (Sf i X)^4) X) volume := by
    apply hS4rawI.congr
    filter_upwards [] with X
    unfold AngleMix.numerator
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hS4V : (∫ X : Point, AngleMix.numerator w R
      (fun i X => (Sf i X)^4) X) =
        ∑ i, w i*(3*(((P i)⁻¹) j j)^2) := by
    calc
      (∫ X : Point, AngleMix.numerator w R
          (fun i X => (Sf i X)^4) X) =
        ∫ X : Point, AngleMix.numerator w R
          (fun i X => (Sf i X^2)^2) X := by
            apply integral_congr_ae
            filter_upwards [] with X
            unfold AngleMix.numerator
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = ∑ i, w i*(3*(((P i)⁻¹) j j)^2) := by
        simpa [R, Sf] using gaussian_axial_cost_value P Y H w hP j 0
  have hvar2 : ∑ i, w i*(((P i)⁻¹) j j)^2 ≤ c^2 := by
    calc
      (∑ i, w i*(((P i)⁻¹) j j)^2) ≤ ∑ i, w i*c^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hv : (((P i)⁻¹) j j)^2 ≤ c^2 := by
          have hc : ((P i)⁻¹) j j ≤ c := by simpa [c] using hvar i
          nlinarith [hvar0 i, hc]
        exact mul_le_mul_of_nonneg_left hv (hw i)
      _ = c^2 := by calc
        (∑ i, w i*c^2) = (∑ i, w i)*c^2 := by rw [← Finset.sum_mul]
        _ = c^2 := by rw [hwSum]; ring
  have hS4Vle : (∫ X : Point, AngleMix.numerator w R
      (fun i X => (Sf i X)^4) X) ≤ 3*c^2 := by
    rw [hS4V]
    calc
      (∑ i, w i*(3*(((P i)⁻¹) j j)^2)) = 3*(∑ i, w i*(((P i)⁻¹) j j)^2) := by
        rw [Finset.mul_sum]
        congr 1
        ext i
        ring
      _ ≤ 3*c^2 := mul_le_mul_of_nonneg_left hvar2 (by norm_num)
  have hraw := posterior_product_square_bound w R Hf Sf alpha hentry hpositive
    hR hHc hSc halpha hH4I hS4I
  rw [hH4V] at hraw
  have hraw' : 2*alpha*(∫ X : Point, AngleMix.density w R X *
      (AngleMix.posterior w R Hf X)^2*(AngleMix.posterior w R Sf X)^2) ≤
      alpha^2*(∑ i, w i*(H i)^4) + 3*c^2 := by
    linarith [hraw, hS4Vle]
  have hupper : alpha^2*(∑ i, w i*(H i)^4)+3*c^2 ≤ 6*c^2 := by
    have h1 := mul_le_mul_of_nonneg_left hH4 (sq_nonneg alpha)
    have hrel : alpha*L=c := by dsimp [alpha]; field_simp
    have hE : alpha^2*(3*L^2) = 3*c^2 := by
      calc
        alpha^2*(3*L^2) = 3*(alpha*L)^2 := by ring
        _ = 3*c^2 := by rw [hrel]
    nlinarith [h1, hE]
  have hfinal : (∫ X : Point, AngleMix.density w R X *
      (AngleMix.posterior w R Hf X)^2*(AngleMix.posterior w R Sf X)^2) ≤ 3*c*L := by
    have htmp : (∫ X : Point, AngleMix.density w R X *
        (AngleMix.posterior w R Hf X)^2*(AngleMix.posterior w R Sf X)^2) ≤
        (6*c^2)/(2*alpha) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*alpha)).2
      calc
        (∫ X : Point, AngleMix.density w R X *
          (AngleMix.posterior w R Hf X)^2*(AngleMix.posterior w R Sf X)^2)*(2*alpha) =
          2*alpha*(∫ X : Point, AngleMix.density w R X *
            (AngleMix.posterior w R Hf X)^2*(AngleMix.posterior w R Sf X)^2) := by ring
        _ ≤ 6*c^2 := hraw'.trans hupper
    have hdiv : (6*c^2)/(2*alpha) = 3*c*L := by
      apply (div_eq_iff (by positivity : 2*alpha ≠ 0)).2
      have hrel : alpha*L=c := by dsimp [alpha]; field_simp
      calc
        6*c^2 = 6*c*(alpha*L) := by rw [hrel]; ring
        _ = (3*c*L)*(2*alpha) := by ring
    rw [hdiv] at htmp
    exact htmp
  have hc : 3*c*L = (207/100)*L := by norm_num [c]
  simpa [R, Hf, Sf] using hfinal.trans_eq hc

/-- The axial posterior fluctuation has the sharp `1.38 L` bound when the
component motion has the stated second/fourth moments and each Gaussian hot
score has precision at most `0.69`. -/
theorem gaussian_axial_noise_bound {n : ℕ}
    (P : Fin n → Mat) (Y : Fin n → Point) (H w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (j : Fin 3) (L : ℝ) (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hH2 : ∑ i, w i*(H i)^2 ≤ L)
    (hH4 : ∑ i, w i*(H i)^4 ≤ 3*L^2)
    (hvar0 : ∀ i, 0 ≤ ((P i)⁻¹) j j)
    (hvar : ∀ i, ((P i)⁻¹) j j ≤ 69/100) :
    (∫ X : Point, AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i X => (TiltMixed.noise w
        (fun k X => normal (P k) (Y k) X)
        (fun k _ => H k) (fun k X => score (P k) (Y k) X j) i X)^2) X) ≤
      (69/50)*L := by
  let c : ℝ := 69/100
  let a : ℝ := c/L
  let R : Fin n → Point → ℝ := fun i X => normal (P i) (Y i) X
  let g : Fin n → Point → ℝ := fun i _ => H i
  let S : Fin n → Point → ℝ := fun i X => score (P i) (Y i) X j
  have ha : 0 < a := by dsimp [a, c]; positivity
  have hpositive := gaussian_mixture_density_pos P Y w hP hw hwSum
  have hpos : ∀ X, TiltMixed.Positive w R X := by
    intro X
    refine ⟨?_, hpositive X⟩
    intro i
    exact mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le
  have hcostI : Integrable (fun X : Point => AngleMix.numerator w R
      (fun i X => (a*(g i X)^2+(S i X)^2)^2) X) volume := by
    simpa [R, g, S] using (gaussian_axial_cost_integral P Y H w hP j a).1
  have hcostV := gaussian_axial_cost_value P Y H w hP j a
  have hcontR : ∀ i, Continuous (R i) := fun i => (normal_smooth (P i) (Y i)).continuous
  have hcontg : ∀ i, Continuous (g i) := fun i => continuous_const
  have hcontS : ∀ i, Continuous (S i) := by
    intro i
    change Continuous (fun X : Point => ((P i)⁻¹ *ᵥ (X - Y i)) j)
    fun_prop
  have hnoiseC := noise_numerator_continuous w R g S hcontR hcontg hcontS hpositive
  have hnoiseI : Integrable (fun X : Point => AngleMix.numerator w R
      (fun i X => (TiltMixed.noise w R g S i X)^2) X) volume := by
    have hdom : Integrable (fun X : Point => (1/(4*a))*AngleMix.numerator w R
        (fun i X => (a*(g i X)^2+(S i X)^2)^2) X) volume :=
      hcostI.const_mul (1/(4*a))
    apply hdom.mono' hnoiseC.aestronglyMeasurable
    filter_upwards [] with X
    have hn0 : 0 ≤ AngleMix.numerator w R
        (fun i X => (TiltMixed.noise w R g S i X)^2) X := by
      unfold AngleMix.numerator
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le)
        (sq_nonneg (TiltMixed.noise w R g S i X))
    have hpt := TiltMixed.Positive.noise_sq (hpos X) g S (le_of_lt ha)
    change 4*a*AngleMix.numerator w R
        (fun i X => (TiltMixed.noise w R g S i X)^2) X ≤
      AngleMix.numerator w R
        (fun i X => (a*(g i X)^2+(S i X)^2)^2) X at hpt
    have hdiv : AngleMix.numerator w R
        (fun i X => (TiltMixed.noise w R g S i X)^2) X ≤
        (1/(4*a))*AngleMix.numerator w R
          (fun i X => (a*(g i X)^2+(S i X)^2)^2) X := by
      calc
        AngleMix.numerator w R
            (fun i X => (TiltMixed.noise w R g S i X)^2) X ≤
            AngleMix.numerator w R
              (fun i X => (a*(g i X)^2+(S i X)^2)^2) X/(4*a) :=
                (le_div_iff₀ (by positivity : 0 < 4*a)).2 (by
                  calc
                    AngleMix.numerator w R
                        (fun i X => (TiltMixed.noise w R g S i X)^2) X*(4*a) =
                      4*a*AngleMix.numerator w R
                        (fun i X => (TiltMixed.noise w R g S i X)^2) X := by ring
                    _ ≤ AngleMix.numerator w R
                        (fun i X => (a*(g i X)^2+(S i X)^2)^2) X := hpt)
        _ = (1/(4*a))*AngleMix.numerator w R
              (fun i X => (a*(g i X)^2+(S i X)^2)^2) X := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg hn0]
    exact hdiv
  have hbound : 4*a*(∫ X : Point, AngleMix.numerator w R
      (fun i X => (TiltMixed.noise w R g S i X)^2) X) ≤
      ∫ X : Point, AngleMix.numerator w R
        (fun i X => (a*(g i X)^2+(S i X)^2)^2) X := by
    calc
      4*a*(∫ X : Point, AngleMix.numerator w R
          (fun i X => (TiltMixed.noise w R g S i X)^2) X) =
        ∫ X : Point, 4*a*AngleMix.numerator w R
          (fun i X => (TiltMixed.noise w R g S i X)^2) X := by
            rw [integral_const_mul]
      _ ≤ ∫ X : Point, AngleMix.numerator w R
          (fun i X => (a*(g i X)^2+(S i X)^2)^2) X := by
            have hnoise' : Integrable (fun X : Point => AngleMix.numerator w R
                (fun i X => (TiltMixed.noise w R g S i X)^2) X) volume := by
              exact hnoiseI
            have hnoiseI : Integrable (fun X : Point => 4*a*AngleMix.numerator w R
                (fun i X => (TiltMixed.noise w R g S i X)^2) X) volume :=
              hnoise'.const_mul (4*a)
            apply integral_mono_ae hnoiseI hcostI
            filter_upwards [] with X
            exact TiltMixed.Positive.noise_sq (hpos X) g S (le_of_lt ha)
  have hcostBound := weighted_axial_cost_bound hw hwSum hH2 hH4 hvar0 hvar
    (le_of_lt ha) (by norm_num [c])
  have hcostEight : ∑ i, w i*(a^2*(H i)^4 + 2*a*(H i)^2*((P i)⁻¹) j j +
      3*(((P i)⁻¹) j j)^2) ≤ 8*c^2 := by
    have hrel : a*L = c := by dsimp [a]; field_simp
    have hcostBound' : ∑ i, w i*(a^2*(H i)^4 + 2*a*(H i)^2*((P i)⁻¹) j j +
        3*(((P i)⁻¹) j j)^2) ≤ 3*a^2*L^2 + 2*a*c*L + 3*c^2 := by
      simpa [c] using hcostBound
    have hEq : 3*a^2*L^2 + 2*a*c*L + 3*c^2 = 8*c^2 := by
      calc
        3*a^2*L^2 + 2*a*c*L + 3*c^2 =
            3*(a*L)^2 + 2*c*(a*L) + 3*c^2 := by ring
        _ = 8*c^2 := by rw [hrel]; ring
    exact hcostBound'.trans_eq hEq
  have hmain : 4*a*(∫ X : Point, AngleMix.numerator w R
      (fun i X => (TiltMixed.noise w R g S i X)^2) X) ≤ 8*c^2 := by
    have hcostV' : (∫ X : Point, AngleMix.numerator w R
        (fun i X => (a*(g i X)^2+(S i X)^2)^2) X) =
      ∑ i, w i*(a^2*(H i)^4 + 2*a*(H i)^2*((P i)⁻¹) j j +
        3*(((P i)⁻¹) j j)^2) := by
          simpa [R, g, S] using hcostV
    rw [hcostV'] at hbound
    exact hbound.trans hcostEight
  have hnoiseBound : (∫ X : Point, AngleMix.numerator w R
      (fun i X => (TiltMixed.noise w R g S i X)^2) X) ≤ 2*c*L := by
    have htmp : (∫ X : Point, AngleMix.numerator w R
        (fun i X => (TiltMixed.noise w R g S i X)^2) X) ≤ (8*c^2)/(4*a) := by
      apply (le_div_iff₀ (show 0 < 4*a by positivity)).2
      calc
        (∫ X : Point, AngleMix.numerator w R
            (fun i X => (TiltMixed.noise w R g S i X)^2) X)*(4*a) =
          4*a*(∫ X : Point, AngleMix.numerator w R
            (fun i X => (TiltMixed.noise w R g S i X)^2) X) := by ring
        _ ≤ 8*c^2 := hmain
    have hrel : a*L = c := by dsimp [a]; field_simp
    have hdiv : (8*c^2)/(4*a) = 2*c*L := by
      apply (div_eq_iff (by positivity : 4*a ≠ 0)).2
      calc
        8*c^2 = 8*c*(a*L) := by rw [hrel]; ring
        _ = (2*c*L)*(4*a) := by ring
    rw [hdiv] at htmp
    exact htmp
  have hc : 2*c*L = (69/50)*L := by norm_num [c]
  simpa [R, g, S] using hnoiseBound.trans_eq hc

/-- Integrated posterior fluctuation estimate obtained from the finite-mixture
Bayes square inequality. The two integrability premises can be discharged from
the Gaussian fourth moments in concrete chart applications. -/
theorem integrated_noise_sq_bound {n : ℕ} (w : Fin n → ℝ)
    (R g S : Fin n → Point → ℝ) (a : ℝ)
    (hpos : ∀ X, TiltMixed.Positive w R X) (ha : 0 ≤ a)
    (hnoise : Integrable
      (fun X : Point => AngleMix.numerator w R
        (fun i Y => (TiltMixed.noise w R g S i Y)^2) X) volume)
    (hcost : Integrable
      (fun X : Point => AngleMix.numerator w R
        (fun i Y => (a*(g i Y)^2+(S i Y)^2)^2) X) volume) :
    4*a*(∫ X : Point, AngleMix.numerator w R
      (fun i Y => (TiltMixed.noise w R g S i Y)^2) X) ≤
      ∫ X : Point, AngleMix.numerator w R
        (fun i Y => (a*(g i Y)^2+(S i Y)^2)^2) X := by
  calc
    4*a*(∫ X : Point, AngleMix.numerator w R
        (fun i Y => (TiltMixed.noise w R g S i Y)^2) X) =
      ∫ X : Point, 4*a*AngleMix.numerator w R
        (fun i Y => (TiltMixed.noise w R g S i Y)^2) X := by
          rw [integral_const_mul]
    _ ≤ ∫ X : Point, AngleMix.numerator w R
        (fun i Y => (a*(g i Y)^2+(S i Y)^2)^2) X := by
          apply integral_mono_ae (hnoise.const_mul _) hcost
          filter_upwards [] with X
          exact TiltMixed.Positive.noise_sq (hpos X) g S ha

/-- Weighted averaging over arbitrary finite outer labels preserves a
linear-in-`L` bound; the only normalization needed is that the outer masses
sum to one. -/
theorem finite_label_average_bound {m : ℕ} (p : Fin m → ℝ)
    (L B : Fin m → ℝ) (hweight : ∀ i, 0 ≤ p i)
    (_hnorm : ∑ i, p i = 1) (hpoint : ∀ i, B i ≤ (69/50)*L i) :
    (∑ i, p i * B i) ≤ (69/50)*(∑ i, p i*L i) := by
  calc
    (∑ i, p i*B i) ≤ ∑ i, p i*((69/50)*L i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hpoint i) (hweight i)
    _ = (69/50)*(∑ i, p i*L i) := by rw [Finset.mul_sum]; congr 1; ext i; ring

end TriGauss
end
end Landau.Sharp
