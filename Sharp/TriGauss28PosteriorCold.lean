module
public import Sharp.TriGauss28Posterior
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

/-- Transverse coordinate indices in `Space 3`. -/
def coldIndex (j : Fin 2) : Fin 3 := ⟨j.val + 1, by omega⟩

/-- Squared transverse norm, with the axial coordinate omitted. -/
def coldNormSq (v : Point) : ℝ := ∑ j : Fin 2, (v (coldIndex j))^2

/-- Fourth-moment envelope for a finite Bayes mixture. If the latent
transverse motion has fourth moment at most `R h²` and the conditional score
has fourth moment at most `T`, the total two-coordinate posterior fluctuation
cost is at most `(R/4 + T) h`. -/
theorem finite_mixture_cold_noise_bound {n : ℕ}
    (w : Fin n → ℝ) (D : Fin n → Point → ℝ)
    (H : Fin n → Point) (S : Fin n → Point → Point)
    (h : ℝ) (Rbound Tbound : ℝ)
    (hentry : ∀ i X, 0 ≤ w i*D i X)
    (hpositive : ∀ X, 0 < AngleMix.density w D X)
    (hDcont : ∀ i, Continuous (D i))
    (hScont : ∀ i, Continuous (S i))
    (hh : 0 < h)
    (hH4I : Integrable (fun X : Point => AngleMix.numerator w D
      (fun i _ => (coldNormSq (H i))^2) X) volume)
    (hS4I : Integrable (fun X : Point => AngleMix.numerator w D
      (fun i X => (coldNormSq (S i X))^2) X) volume)
    (hH4 : (∫ X : Point, AngleMix.numerator w D
      (fun i _ => (coldNormSq (H i))^2) X) ≤ Rbound*h^2)
    (hS4 : (∫ X : Point, AngleMix.numerator w D
      (fun i X => (coldNormSq (S i X))^2) X) ≤ Tbound) :
    (∫ X : Point, ∑ j : Fin 2, AngleMix.numerator w D
      (fun i X => (TiltMixed.noise w D
        (fun k _ => H k (coldIndex j))
        (fun k X => (S k X) (coldIndex j)) i X)^2) X) ≤
        (Rbound/4 + Tbound)*h := by
  let hp : ∀ X, TiltMixed.Positive w D X := fun X => ⟨fun i => hentry i X, hpositive X⟩
  let g : Fin 2 → Fin n → Point → ℝ := fun j i _ => H i (coldIndex j)
  let q : Fin 2 → Fin n → Point → ℝ := fun j i X => (S i X) (coldIndex j)
  let ncost : Fin 2 → Point → ℝ := fun j X => AngleMix.numerator w D
    (fun i X => (TiltMixed.noise w D (g j) (q j) i X)^2) X
  let mh : Point → ℝ := fun X => AngleMix.numerator w D
    (fun i _ => (coldNormSq (H i))^2) X
  let ms : Point → ℝ := fun X => AngleMix.numerator w D
    (fun i X => (coldNormSq (S i X))^2) X
  have hcoordS : ∀ i j, Continuous (fun X : Point => (S i X) (coldIndex j)) := by
    intro i j
    fun_prop
  have hnoiseCont : ∀ j : Fin 2, Continuous (ncost j) := by
    intro j
    exact noise_numerator_continuous w D (g j) (q j) hDcont
      (fun i => continuous_const) (fun i => hcoordS i j) hpositive
  have hpoint : ∀ X,
      (∑ j : Fin 2, ncost j X) ≤ (1/(4*h))*mh X + h*ms X := by
    intro X
    let ρ := TiltMixed.bayes w D X
    letI : IsProbabilityMeasure ρ := (hp X).prob
    let A : Fin 2 → ℝ := fun j => ∫ i, (H i (coldIndex j))^2 ∂ρ
    let B : Fin 2 → ℝ := fun j => ∫ i, ((S i X) (coldIndex j))^2 ∂ρ
    have hA0 : ∀ j, 0 ≤ A j := by
      intro j
      exact integral_nonneg fun i => sq_nonneg (H i (coldIndex j))
    have hB0 : ∀ j, 0 ≤ B j := by
      intro j
      exact integral_nonneg fun i => sq_nonneg ((S i X) (coldIndex j))
    have hnoiseCoord : ∀ j : Fin 2,
        (∫ i, (TiltMixed.noise w D (g j) (q j) i X)^2 ∂ρ) ≤ A j*B j := by
      intro j
      have hmemH : MemLp (fun i : Fin n => H i (coldIndex j)) 2 ρ := by
        dsimp [ρ, TiltMixed.bayes]
        exact TiltMixed.discrete_lp _ _
      have hmemS : MemLp (fun i : Fin n => (S i X) (coldIndex j)) 2 ρ := by
        dsimp [ρ, TiltMixed.bayes]
        exact TiltMixed.discrete_lp _ _
      have hfluct := TiltMixed.posterior hmemH hmemS
      have heq : ∀ i, TiltMixed.noise w D (g j) (q j) i X =
          TiltMixed.fluctuation ρ (fun k => H k (coldIndex j))
            (fun k => (S k X) (coldIndex j)) i := by
        intro i
        exact (hp X).noise_eq (fun k _ => H k (coldIndex j))
          (fun k X => (S k X) (coldIndex j)) i
      have hnoiseEq : (∫ i, (TiltMixed.noise w D (g j) (q j) i X)^2 ∂ρ) =
          ∫ i, (TiltMixed.fluctuation ρ (fun k => H k (coldIndex j))
            (fun k => (S k X) (coldIndex j)) i)^2 ∂ρ := by
        apply integral_congr_ae
        filter_upwards [] with i
        rw [heq i]
      rw [hnoiseEq]
      simpa [A, B] using hfluct
    have hA : (∑ j : Fin 2, A j) = ∫ i, coldNormSq (H i) ∂ρ := by
      change (∑ j : Fin 2, ∫ i, H i (coldIndex j)^2 ∂ρ) = _
      dsimp [ρ, TiltMixed.bayes]
      rw [← integral_finsetSum Finset.univ (fun j hj =>
        (TiltMixed.discrete_lp (fun i => AngleMix.posteriorWeight w D i X)
          (fun i => H i (coldIndex j))).integrable_sq)]
      apply integral_congr_ae
      filter_upwards [] with i
      simp [coldNormSq, Fin.sum_univ_two]
    have hB : (∑ j : Fin 2, B j) = ∫ i, coldNormSq (S i X) ∂ρ := by
      change (∑ j : Fin 2, ∫ i, (S i X) (coldIndex j)^2 ∂ρ) = _
      dsimp [ρ, TiltMixed.bayes]
      rw [← integral_finsetSum Finset.univ (fun j hj =>
        (TiltMixed.discrete_lp (fun i => AngleMix.posteriorWeight w D i X)
          (fun i => (S i X) (coldIndex j))).integrable_sq)]
      apply integral_congr_ae
      filter_upwards [] with i
      simp [coldNormSq, Fin.sum_univ_two]
    have hsumprod : (∑ j : Fin 2, A j*B j) ≤ (∑ j : Fin 2, A j)*(∑ j : Fin 2, B j) := by
      simp only [Fin.sum_univ_two]
      have hcross0 := mul_nonneg (hA0 0) (hB0 1)
      have hcross1 := mul_nonneg (hA0 1) (hB0 0)
      nlinarith
    have hsumNoise : (∑ j : Fin 2, ncost j X) ≤
        (∫ i, coldNormSq (H i) ∂ρ)^2 * AngleMix.density w D X/(4*h) +
          h*AngleMix.density w D X*(∫ i, coldNormSq (S i X) ∂ρ)^2 := by
      calc
        (∑ j : Fin 2, ncost j X) =
          AngleMix.density w D X *
            (∑ j : Fin 2, ∫ i, (TiltMixed.noise w D (g j) (q j) i X)^2 ∂ρ) := by
              calc
                (∑ j : Fin 2, ncost j X) =
                    ∑ j : Fin 2, AngleMix.density w D X *
                      (∫ i, (TiltMixed.noise w D (g j) (q j) i X)^2 ∂ρ) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  have hrec := (hp X).numerator_eq
                    (fun i Z => (TiltMixed.noise w D (g j) (q j) i Z)^2)
                  simpa [ncost] using hrec
                _ = AngleMix.density w D X *
                    (∑ j : Fin 2, ∫ i, (TiltMixed.noise w D (g j) (q j) i X)^2 ∂ρ) := by
                  rw [← Finset.mul_sum]
        _ ≤ AngleMix.density w D X * (∑ j : Fin 2, A j*B j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => hnoiseCoord j)
            (le_of_lt (hpositive X))
        _ ≤ AngleMix.density w D X * ((∑ j : Fin 2, A j)*(∑ j : Fin 2, B j)) :=
          mul_le_mul_of_nonneg_left hsumprod (le_of_lt (hpositive X))
        _ = AngleMix.density w D X *
            ((∫ i, coldNormSq (H i) ∂ρ)*(∫ i, coldNormSq (S i X) ∂ρ)) := by rw [← hA, ← hB]
        _ ≤ (∫ i, coldNormSq (H i) ∂ρ)^2 * AngleMix.density w D X/(4*h) +
            h*AngleMix.density w D X*(∫ i, coldNormSq (S i X) ∂ρ)^2 := by
          have hYoung : (∫ i, coldNormSq (H i) ∂ρ)*(∫ i, coldNormSq (S i X) ∂ρ) ≤
              (∫ i, coldNormSq (H i) ∂ρ)^2/(4*h) +
                h*(∫ i, coldNormSq (S i X) ∂ρ)^2 := by
            have hsq : 0 ≤ ((∫ i, coldNormSq (H i) ∂ρ)-
                2*h*(∫ i, coldNormSq (S i X) ∂ρ))^2 := sq_nonneg _
            have hmul : 4*h*(∫ i, coldNormSq (H i) ∂ρ)*
                (∫ i, coldNormSq (S i X) ∂ρ) ≤
                (∫ i, coldNormSq (H i) ∂ρ)^2 +
                  4*h^2*(∫ i, coldNormSq (S i X) ∂ρ)^2 := by nlinarith [hsq]
            calc
              (∫ i, coldNormSq (H i) ∂ρ)*(∫ i, coldNormSq (S i X) ∂ρ) =
                (4*h*(∫ i, coldNormSq (H i) ∂ρ)*
                  (∫ i, coldNormSq (S i X) ∂ρ))/(4*h) := by field_simp
              _ ≤ ((∫ i, coldNormSq (H i) ∂ρ)^2+
                  4*h^2*(∫ i, coldNormSq (S i X) ∂ρ)^2)/(4*h) :=
                div_le_div_of_nonneg_right hmul (by positivity)
              _ = (∫ i, coldNormSq (H i) ∂ρ)^2/(4*h) +
                  h*(∫ i, coldNormSq (S i X) ∂ρ)^2 := by field_simp
          have hd := hpositive X
          calc
            AngleMix.density w D X*((∫ i, coldNormSq (H i) ∂ρ)*
                (∫ i, coldNormSq (S i X) ∂ρ)) ≤
              AngleMix.density w D X*((∫ i, coldNormSq (H i) ∂ρ)^2/(4*h) +
                h*(∫ i, coldNormSq (S i X) ∂ρ)^2) :=
              mul_le_mul_of_nonneg_left hYoung hd.le
            _ = (∫ i, coldNormSq (H i) ∂ρ)^2 * AngleMix.density w D X/(4*h) +
                h*AngleMix.density w D X*(∫ i, coldNormSq (S i X) ∂ρ)^2 := by ring
    have hJH : (∫ i, coldNormSq (H i) ∂ρ)^2 ≤
        ∫ i, (coldNormSq (H i))^2 ∂ρ :=
      TiltMixed.jensen (fun i => coldNormSq (H i)) (by
        dsimp [ρ, TiltMixed.bayes]
        exact TiltMixed.discrete_lp _ _)
    have hJS : (∫ i, coldNormSq (S i X) ∂ρ)^2 ≤
        ∫ i, (coldNormSq (S i X))^2 ∂ρ :=
      TiltMixed.jensen (fun i => coldNormSq (S i X)) (by
        dsimp [ρ, TiltMixed.bayes]
        exact TiltMixed.discrete_lp _ _)
    have hrecH := (hp X).numerator_eq (fun i _ => (coldNormSq (H i))^2)
    have hrecS := (hp X).numerator_eq (fun i X => (coldNormSq (S i X))^2)
    have hdensity : 0 ≤ AngleMix.density w D X := (hpositive X).le
    calc
      (∑ j : Fin 2, ncost j X) ≤
          (∫ i, coldNormSq (H i) ∂ρ)^2 * AngleMix.density w D X/(4*h) +
            h*AngleMix.density w D X*(∫ i, coldNormSq (S i X) ∂ρ)^2 := hsumNoise
      _ ≤ (∫ i, (coldNormSq (H i))^2 ∂ρ) * AngleMix.density w D X/(4*h) +
            h*AngleMix.density w D X*(∫ i, (coldNormSq (S i X))^2 ∂ρ) := by
          gcongr
      _ = (1/(4*h))*mh X + h*ms X := by
          dsimp [mh, ms]
          rw [hrecH, hrecS]
          dsimp [ρ]
          ring
  have hsumCont : Continuous (fun X : Point => ∑ j : Fin 2, ncost j X) :=
    continuous_finsetSum Finset.univ (fun j hj => hnoiseCont j)
  have hboundCont : Integrable (fun X : Point => (1/(4*h))*mh X+h*ms X) volume :=
    (hH4I.const_mul (1/(4*h))).add (hS4I.const_mul h)
  have hsumI : Integrable (fun X : Point => ∑ j : Fin 2, ncost j X) volume := by
    apply hboundCont.mono' hsumCont.aestronglyMeasurable
    filter_upwards [] with X
    have hn : 0 ≤ ∑ j : Fin 2, ncost j X := by
      apply Finset.sum_nonneg
      intro j hj
      unfold ncost AngleMix.numerator
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hentry i X) (sq_nonneg _)
    have hb := hpoint X
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hb
  have hInt : (∫ X : Point, (∑ j : Fin 2, ncost j X)) ≤
      ∫ X : Point, ((1/(4*h))*mh X+h*ms X) := by
    apply integral_mono_ae hsumI hboundCont
    filter_upwards [] with X
    exact hpoint X
  calc
    (∫ X : Point, ∑ j : Fin 2, ncost j X) ≤
        (1/(4*h))*(∫ X : Point, mh X)+h*(∫ X : Point, ms X) := by
      calc
        (∫ X : Point, ∑ j : Fin 2, ncost j X) ≤
            ∫ X : Point, ((1/(4*h))*mh X+h*ms X) := hInt
        _ = (1/(4*h))*(∫ X : Point, mh X)+h*(∫ X : Point, ms X) := by
          rw [integral_add (hH4I.const_mul (1/(4*h))) (hS4I.const_mul h),
            integral_const_mul, integral_const_mul]
    _ ≤ (1/(4*h))*(Rbound*h^2)+h*Tbound := by
      exact add_le_add (mul_le_mul_of_nonneg_left hH4 (by positivity))
        (mul_le_mul_of_nonneg_left hS4 (le_of_lt hh))
    _ = (Rbound/4+Tbound)*h := by field_simp [ne_of_gt hh]

/-- The preceding finite-mixture estimate for the actual normalized
three-dimensional Gaussian kernels and their precision scores. The moment
premises are intentionally exposed so finite angle laws can be substituted
without changing the statement. -/
theorem gaussian_cold_noise_bound {n : ℕ}
    (P : Fin n → Mat) (Y H : Fin n → Point) (w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (hw : ∀ i, 0 ≤ w i)
    (hpositive : ∀ X, 0 < AngleMix.density w
      (fun i X => normal (P i) (Y i) X) X)
    (h : ℝ) (Rbound Tbound : ℝ) (hh : 0 < h)
    (hH4I : Integrable (fun X : Point => AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i _ => (coldNormSq (H i))^2) X) volume)
    (hS4I : Integrable (fun X : Point => AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i X => (coldNormSq (score (P i) (Y i) X))^2) X) volume)
    (hH4 : (∫ X : Point, AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i _ => (coldNormSq (H i))^2) X) ≤ Rbound*h^2)
    (hS4 : (∫ X : Point, AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i X => (coldNormSq (score (P i) (Y i) X))^2) X) ≤ Tbound) :
    (∫ X : Point, ∑ j : Fin 2, AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i X => (TiltMixed.noise w (fun k X => normal (P k) (Y k) X)
        (fun k _ => H k (coldIndex j))
        (fun k X => score (P k) (Y k) X (coldIndex j)) i X)^2) X) ≤
        (Rbound/4+Tbound)*h := by
  let D : Fin n → Point → ℝ := fun i X => normal (P i) (Y i) X
  let S : Fin n → Point → Point := fun i X => score (P i) (Y i) X
  have hentry : ∀ i X, 0 ≤ w i*D i X := by
    intro i X
    exact mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le
  have hDcont : ∀ i, Continuous (D i) := fun i => (normal_smooth (P i) (Y i)).continuous
  have hScont : ∀ i, Continuous (S i) := by
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun X : Point => ((P i)⁻¹ *ᵥ (X - Y i)) j)
    fun_prop
  simpa [D, S] using finite_mixture_cold_noise_bound w D H S h Rbound Tbound
    hentry hpositive hDcont hScont hh hH4I hS4I hH4 hS4

end TriGauss
end
end Landau.Sharp
