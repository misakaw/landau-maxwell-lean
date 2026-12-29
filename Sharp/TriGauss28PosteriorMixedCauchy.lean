module
public import Sharp.TriGauss28PosteriorColdMoments
public import Sharp.TriBayes28GaussianRegular
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace TriGauss

/-- Cauchy--Schwarz for a finite mixture of component measures. The statement
is in full-space integral form and permits zero component weights and zero
second moments. -/
theorem finite_mixture_integral_cauchy {n : ℕ}
    (w : Fin n → ℝ) (D F G : Fin n → Point → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hD : ∀ i X, 0 ≤ D i X)
    (hDcont : ∀ i, Continuous (D i))
    (hFcont : ∀ i, Continuous (F i)) (hGcont : ∀ i, Continuous (G i))
    (hF2 : ∀ i, Integrable (fun X : Point => D i X*(F i X)^2) volume)
    (hG2 : ∀ i, Integrable (fun X : Point => D i X*(G i X)^2) volume) :
    (∑ i, w i*(∫ X : Point, D i X*F i X*G i X))^2 ≤
      (∑ i, w i*(∫ X : Point, D i X*(F i X)^2)) *
        (∑ i, w i*(∫ X : Point, D i X*(G i X)^2)) := by
  let A : Fin n → ℝ := fun i => ∫ X : Point, D i X*(F i X)^2
  let B : Fin n → ℝ := fun i => ∫ X : Point, D i X*(G i X)^2
  let C : Fin n → ℝ := fun i => ∫ X : Point, D i X*F i X*G i X
  have hA0 : ∀ i, 0 ≤ A i := by
    intro i
    exact integral_nonneg fun X => mul_nonneg (hD i X) (sq_nonneg _)
  have hB0 : ∀ i, 0 ≤ B i := by
    intro i
    exact integral_nonneg fun X => mul_nonneg (hD i X) (sq_nonneg _)
  have hCint : ∀ i, Integrable (fun X : Point => D i X*F i X*G i X) volume := by
    intro i
    let f : Point → ℝ := fun X => Real.sqrt (D i X)*F i X
    let g : Point → ℝ := fun X => Real.sqrt (D i X)*G i X
    have hfcont : Continuous f := by
      dsimp [f]
      exact Real.continuous_sqrt.comp (hDcont i) |>.mul (hFcont i)
    have hgcont : Continuous g := by
      dsimp [g]
      exact Real.continuous_sqrt.comp (hDcont i) |>.mul (hGcont i)
    have hf2 : Integrable (fun X : Point => f X^2) volume := by
      have heq : (fun X : Point => f X^2) = fun X => D i X*(F i X)^2 := by
        funext X
        dsimp [f]
        rw [mul_pow, Real.sq_sqrt (hD i X)]
      rw [heq]
      exact hF2 i
    have hg2 : Integrable (fun X : Point => g X^2) volume := by
      have heq : (fun X : Point => g X^2) = fun X => D i X*(G i X)^2 := by
        funext X
        dsimp [g]
        rw [mul_pow, Real.sq_sqrt (hD i X)]
      rw [heq]
      exact hG2 i
    have hfm : MemLp f 2 volume :=
      (memLp_two_iff_integrable_sq hfcont.aestronglyMeasurable).2 hf2
    have hgm : MemLp g 2 volume :=
      (memLp_two_iff_integrable_sq hgcont.aestronglyMeasurable).2 hg2
    have heq : (fun X : Point => D i X*F i X*G i X) = fun X => f X*g X := by
      funext X
      dsimp [f, g]
      calc
        D i X*F i X*G i X =
            (Real.sqrt (D i X)*Real.sqrt (D i X))*F i X*G i X := by
              have hs : Real.sqrt (D i X)*Real.sqrt (D i X) = D i X := by
                nlinarith [Real.sq_sqrt (hD i X)]
              rw [hs]
        _ = Real.sqrt (D i X)*F i X*(Real.sqrt (D i X)*G i X) := by ring
    rw [heq]
    exact hfm.integrable_mul hgm
  have hper : ∀ i, |C i| ≤ Real.sqrt (A i)*Real.sqrt (B i) := by
    intro i
    let f : Point → ℝ := fun X => Real.sqrt (D i X)*F i X
    let g : Point → ℝ := fun X => Real.sqrt (D i X)*G i X
    have hfcont : Continuous f := by
      dsimp [f]
      exact Real.continuous_sqrt.comp (hDcont i) |>.mul (hFcont i)
    have hgcont : Continuous g := by
      dsimp [g]
      exact Real.continuous_sqrt.comp (hDcont i) |>.mul (hGcont i)
    have hf2 : Integrable (fun X : Point => f X^2) volume := by
      have heq : (fun X : Point => f X^2) = fun X => D i X*(F i X)^2 := by
        funext X
        dsimp [f]
        rw [mul_pow, Real.sq_sqrt (hD i X)]
      rw [heq]
      exact hF2 i
    have hg2 : Integrable (fun X : Point => g X^2) volume := by
      have heq : (fun X : Point => g X^2) = fun X => D i X*(G i X)^2 := by
        funext X
        dsimp [g]
        rw [mul_pow, Real.sq_sqrt (hD i X)]
      rw [heq]
      exact hG2 i
    have hfm : MemLp f 2 volume :=
      (memLp_two_iff_integrable_sq hfcont.aestronglyMeasurable).2 hf2
    have hgm : MemLp g 2 volume :=
      (memLp_two_iff_integrable_sq hgcont.aestronglyMeasurable).2 hg2
    have hcs := integral_mul_cauchy_schwarz hfm hgm
    have hI : (∫ X : Point, f X*g X) = C i := by
      have heq : (fun X : Point => f X*g X) =
          fun X => D i X*F i X*G i X := by
        funext X
        dsimp [f, g]
        calc
          Real.sqrt (D i X)*F i X*(Real.sqrt (D i X)*G i X) =
              (Real.sqrt (D i X)*Real.sqrt (D i X))*F i X*G i X := by ring
          _ = D i X*F i X*G i X := by
            have hs : Real.sqrt (D i X)*Real.sqrt (D i X) = D i X := by
              nlinarith [Real.sq_sqrt (hD i X)]
            rw [hs]
      rw [heq]
    have hAeq : (∫ X : Point, f X^2) = A i := by
      have heq : (fun X : Point => f X^2) = fun X => D i X*(F i X)^2 := by
        funext X
        dsimp [f]
        rw [mul_pow, Real.sq_sqrt (hD i X)]
      rw [heq]
    have hBeq : (∫ X : Point, g X^2) = B i := by
      have heq : (fun X : Point => g X^2) = fun X => D i X*(G i X)^2 := by
        funext X
        dsimp [g]
        rw [mul_pow, Real.sq_sqrt (hD i X)]
      rw [heq]
    rw [hI, hAeq, hBeq] at hcs
    exact hcs
  have hsumAbs : |∑ i, w i*C i| ≤
      Real.sqrt (∑ i, w i*A i)*Real.sqrt (∑ i, w i*B i) := by
    calc
      |∑ i, w i*C i| ≤ ∑ i, |w i*C i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, w i*|C i| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_mul, abs_of_nonneg (hw i)]
      _ ≤ ∑ i, w i*(Real.sqrt (A i)*Real.sqrt (B i)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hper i) (hw i)
      _ = ∑ i, Real.sqrt (w i*A i)*Real.sqrt (w i*B i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Real.sqrt_mul (hw i) (A i), Real.sqrt_mul (hw i) (B i)]
        calc
          w i*(Real.sqrt (A i)*Real.sqrt (B i)) =
              (Real.sqrt (w i)*Real.sqrt (w i))*(Real.sqrt (A i)*Real.sqrt (B i)) := by
                have hs : Real.sqrt (w i)*Real.sqrt (w i) = w i := by
                  nlinarith [Real.sq_sqrt (hw i)]
                rw [hs]
          _ = (Real.sqrt (w i)*Real.sqrt (A i))*
              (Real.sqrt (w i)*Real.sqrt (B i)) := by ring
      _ ≤ Real.sqrt (∑ i, w i*A i)*Real.sqrt (∑ i, w i*B i) := by
        exact Real.sum_sqrt_mul_sqrt_le Finset.univ
          (fun i => mul_nonneg (hw i) (hA0 i))
          (fun i => mul_nonneg (hw i) (hB0 i))
  have hAall : 0 ≤ ∑ i, w i*A i := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i) (hA0 i)
  have hBall : 0 ≤ ∑ i, w i*B i := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i) (hB0 i)
  calc
    (∑ i, w i*C i)^2 = |∑ i, w i*C i|^2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (∑ i, w i*A i)*Real.sqrt (∑ i, w i*B i))^2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsumAbs 2
    _ = (∑ i, w i*A i)*(∑ i, w i*B i) := by
      rw [mul_pow, Real.sq_sqrt hAall, Real.sq_sqrt hBall]

/-- A component-square/posterior-score bound. It controls the actual hidden
component `H²` multiplied by the square of the observed mixture score. -/
theorem posterior_component_square_score_bound {n : ℕ}
    (w : Fin n → ℝ) (R H S : Fin n → Point → ℝ)
    (Hbound Sbound : ℝ)
    (hentry : ∀ i X, 0 ≤ w i*R i X)
    (hpositive : ∀ X, 0 < AngleMix.density w R X)
    (hRcont : ∀ i, Continuous (R i))
    (hHcont : ∀ i, Continuous (H i)) (hScont : ∀ i, Continuous (S i))
    (hH4I : Integrable (fun X : Point => AngleMix.numerator w R
      (fun i X => (H i X)^4) X) volume)
    (hS4I : Integrable (fun X : Point => AngleMix.numerator w R
      (fun i X => (S i X)^4) X) volume)
    (hH4 : (∫ X : Point, AngleMix.numerator w R
      (fun i X => (H i X)^4) X) ≤ Hbound)
    (hS4 : (∫ X : Point, AngleMix.numerator w R
      (fun i X => (S i X)^4) X) ≤ Sbound) :
    (∫ X : Point, AngleMix.numerator w R
      (fun i X => (H i X)^2) X * (AngleMix.posterior w R S X)^2) ≤
        Real.sqrt (Hbound*Sbound) := by
  let D : Point → ℝ := AngleMix.density w R
  let A : Point → ℝ := AngleMix.posterior w R (fun i X => (H i X)^4)
  let B : Point → ℝ := AngleMix.posterior w R (fun i X => (S i X)^4)
  let F : Point → ℝ := fun X => Real.sqrt (D X*A X)
  let G : Point → ℝ := fun X => Real.sqrt (D X*B X)
  have hpos : ∀ X, TiltMixed.Positive w R X := fun X => ⟨fun i => hentry i X, hpositive X⟩
  have hDcont : Continuous D := by
    dsimp [D, AngleMix.density]
    exact continuous_finsetSum Finset.univ (fun i hi => continuous_const.mul (hRcont i))
  have hAcont : Continuous A := by
    dsimp [A]
    exact posterior_continuous hRcont (fun i => (hHcont i).pow 4) hpositive
  have hBcont : Continuous B := by
    dsimp [B]
    exact posterior_continuous hRcont (fun i => (hScont i).pow 4) hpositive
  have hA0 : ∀ X, 0 ≤ A X := by
    intro X
    have hp := hpos X
    change 0 ≤ AngleMix.posterior w R (fun i x => (H i x)^4) X
    rw [← hp.expect (fun i x => (H i x)^4)]
    exact integral_nonneg fun i => by positivity
  have hB0 : ∀ X, 0 ≤ B X := by
    intro X
    have hp := hpos X
    change 0 ≤ AngleMix.posterior w R (fun i x => (S i x)^4) X
    rw [← hp.expect (fun i x => (S i x)^4)]
    exact integral_nonneg fun i => by positivity
  have hFcont : Continuous F := by
    dsimp [F]
    exact Real.continuous_sqrt.comp (hDcont.mul hAcont)
  have hGcont : Continuous G := by
    dsimp [G]
    exact Real.continuous_sqrt.comp (hDcont.mul hBcont)
  have hF2 : Integrable (fun X : Point => F X^2) volume := by
    have heq : (fun X : Point => F X^2) =
        fun X => AngleMix.numerator w R (fun i X => (H i X)^4) X := by
      funext X
      dsimp [F, A, D]
      rw [Real.sq_sqrt (mul_nonneg (hpositive X).le (hA0 X))]
      exact AngleMix.reconstruct_numerator w R (fun i X => (H i X)^4) X
        (hpositive X).ne'
    rw [heq]
    exact hH4I
  have hG2 : Integrable (fun X : Point => G X^2) volume := by
    have heq : (fun X : Point => G X^2) =
        fun X => AngleMix.numerator w R (fun i X => (S i X)^4) X := by
      funext X
      dsimp [G, B, D]
      rw [Real.sq_sqrt (mul_nonneg (hpositive X).le (hB0 X))]
      exact AngleMix.reconstruct_numerator w R (fun i X => (S i X)^4) X
        (hpositive X).ne'
    rw [heq]
    exact hS4I
  have hFmem : MemLp F 2 volume :=
    (memLp_two_iff_integrable_sq hFcont.aestronglyMeasurable).2 hF2
  have hGmem : MemLp G 2 volume :=
    (memLp_two_iff_integrable_sq hGcont.aestronglyMeasurable).2 hG2
  have hprodI : Integrable (fun X : Point => F X*G X) volume := hFmem.integrable_mul hGmem
  have hpoint : ∀ X, AngleMix.numerator w R (fun i x => (H i x)^2) X *
      (AngleMix.posterior w R S X)^2 ≤ F X*G X := by
    intro X
    have hp := hpos X
    let a := AngleMix.posterior w R (fun i x => (H i x)^2) X
    let b := AngleMix.posterior w R S X
    let aa := A X
    let bb := B X
    have ha0 : 0 ≤ a := by
      change 0 ≤ AngleMix.posterior w R (fun i x => (H i x)^2) X
      rw [← hp.expect (fun i x => (H i x)^2)]
      exact integral_nonneg fun i => sq_nonneg (H i X)
    have hJH : a^2 ≤ aa := by
      letI : IsProbabilityMeasure (TiltMixed.bayes w R X) := hp.prob
      have hm : MemLp (fun i : Fin n => (H i X)^2) 2 (TiltMixed.bayes w R X) := by
        unfold TiltMixed.bayes
        exact TiltMixed.discrete_lp _ _
      have hj := TiltMixed.jensen (fun i : Fin n => (H i X)^2) hm
      have hj' : (∫ i, (H i X)^2 ∂TiltMixed.bayes w R X)^2 ≤
          ∫ i, (H i X)^4 ∂TiltMixed.bayes w R X := by
        calc
          (∫ i, (H i X)^2 ∂TiltMixed.bayes w R X)^2 ≤
              ∫ i, ((H i X)^2)^2 ∂TiltMixed.bayes w R X := hj
          _ = ∫ i, (H i X)^4 ∂TiltMixed.bayes w R X := by
            apply integral_congr_ae
            filter_upwards [] with i
            ring
      change (AngleMix.posterior w R (fun i x => (H i x)^2) X)^2 ≤
        AngleMix.posterior w R (fun i x => (H i x)^4) X
      rw [← hp.expect (fun i x => (H i x)^2), ← hp.expect (fun i x => (H i x)^4)]
      exact hj'
    have hJS : b^4 ≤ bb := by
      have hj := posterior_fourth hp (f:=S)
      simpa [b, bb, B] using hj
    have hbb0 : 0 ≤ bb := hB0 X
    have hprod : (a*b^2)^2 ≤ aa*bb := by
      calc
        (a*b^2)^2 = a^2*b^4 := by ring
        _ ≤ aa*b^4 := mul_le_mul_of_nonneg_right hJH (by positivity)
        _ ≤ aa*bb := mul_le_mul_of_nonneg_left hJS (hA0 X)
    have hab0 : 0 ≤ a*b^2 := mul_nonneg ha0 (sq_nonneg b)
    have hroot : a*b^2 ≤ Real.sqrt (aa*bb) := by
      apply (sq_le_sq₀ hab0 (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (mul_nonneg (hA0 X) hbb0)]
      exact hprod
    have hnum : AngleMix.numerator w R (fun i x => (H i x)^2) X = D X*a := by
      simpa [D, a] using
        (AngleMix.reconstruct_numerator w R (fun i x => (H i x)^2) X (hpositive X).ne').symm
    calc
      AngleMix.numerator w R (fun i x => (H i x)^2) X *
          (AngleMix.posterior w R S X)^2 = D X*a*b^2 := by
            rw [hnum]
      _ = D X*(a*b^2) := by ring
      _ ≤ D X*Real.sqrt (aa*bb) := by
        simpa [D] using mul_le_mul_of_nonneg_left hroot (hpositive X).le
      _ = F X*G X := by
            dsimp [F, G, D, aa, bb]
            have hD := (hpositive X).le
            rw [Real.sqrt_mul (hA0 X) bb,
              Real.sqrt_mul hD (A X), Real.sqrt_mul hD (B X)]
            calc
              AngleMix.density w R X * (Real.sqrt (A X) * Real.sqrt (B X)) =
                  (Real.sqrt (AngleMix.density w R X) *
                    Real.sqrt (AngleMix.density w R X)) *
                    (Real.sqrt (A X) * Real.sqrt (B X)) := by
                      have hs : Real.sqrt (AngleMix.density w R X) *
                          Real.sqrt (AngleMix.density w R X) =
                          AngleMix.density w R X := by nlinarith [Real.sq_sqrt hD]
                      rw [hs]
              _ = (Real.sqrt (AngleMix.density w R X) * Real.sqrt (A X)) *
                    (Real.sqrt (AngleMix.density w R X) * Real.sqrt (B X)) := by ring
  have hleftCont : Continuous (fun X : Point => AngleMix.numerator w R
      (fun i X => (H i X)^2) X * (AngleMix.posterior w R S X)^2) := by
    have hn : Continuous (AngleMix.numerator w R (fun i X => (H i X)^2)) := by
      unfold AngleMix.numerator
      exact continuous_finsetSum Finset.univ (fun i hi =>
        (continuous_const.mul (hRcont i)).mul ((hHcont i).pow 2))
    exact hn.mul ((posterior_continuous hRcont hScont hpositive).pow 2)
  have hleftI : Integrable (fun X : Point => AngleMix.numerator w R
      (fun i X => (H i X)^2) X * (AngleMix.posterior w R S X)^2) volume := by
    apply hprodI.mono' hleftCont.aestronglyMeasurable
    filter_upwards [] with X
    have hn0 : 0 ≤ AngleMix.numerator w R (fun i X => (H i X)^2) X := by
      unfold AngleMix.numerator
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hentry i X) (sq_nonneg _)
    have hle := hpoint X
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn0 (sq_nonneg _))]
    exact hle
  have hInt : (∫ X : Point, AngleMix.numerator w R
      (fun i X => (H i X)^2) X * (AngleMix.posterior w R S X)^2) ≤
      ∫ X : Point, F X*G X := by
    apply integral_mono_ae hleftI hprodI
    filter_upwards [] with X
    exact hpoint X
  have hAint : 0 ≤ ∫ X : Point, AngleMix.numerator w R
      (fun i X => (H i X)^4) X := integral_nonneg fun X => by
    unfold AngleMix.numerator
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hentry i X) (by positivity)
  have hBint : 0 ≤ ∫ X : Point, AngleMix.numerator w R
      (fun i X => (S i X)^4) X := integral_nonneg fun X => by
    unfold AngleMix.numerator
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hentry i X) (by positivity)
  have hbound0 : 0 ≤ Hbound := le_trans hAint hH4
  have hbound1 : 0 ≤ Sbound := le_trans hBint hS4
  have hF2eq : (∫ X : Point, F X^2) =
      ∫ X : Point, AngleMix.numerator w R (fun i X => (H i X)^4) X := by
    apply integral_congr_ae
    filter_upwards [] with X
    dsimp [F, A, D]
    rw [Real.sq_sqrt (mul_nonneg (hpositive X).le (hA0 X))]
    exact AngleMix.reconstruct_numerator w R (fun i X => (H i X)^4) X
      (hpositive X).ne'
  have hG2eq : (∫ X : Point, G X^2) =
      ∫ X : Point, AngleMix.numerator w R (fun i X => (S i X)^4) X := by
    apply integral_congr_ae
    filter_upwards [] with X
    dsimp [G, B, D]
    rw [Real.sq_sqrt (mul_nonneg (hpositive X).le (hB0 X))]
    exact AngleMix.reconstruct_numerator w R (fun i X => (S i X)^4) X
      (hpositive X).ne'
  calc
    (∫ X : Point, AngleMix.numerator w R (fun i X => (H i X)^2) X *
        (AngleMix.posterior w R S X)^2) ≤ ∫ X : Point, F X*G X := hInt
    _ ≤ Real.sqrt (∫ X : Point, F X^2)*Real.sqrt (∫ X : Point, G X^2) :=
      le_trans (le_abs_self _) (integral_mul_cauchy_schwarz hFmem hGmem)
    _ ≤ Real.sqrt Hbound*Real.sqrt Sbound := by
      exact mul_le_mul
        (Real.sqrt_le_sqrt (by rw [hF2eq]; exact hH4))
        (Real.sqrt_le_sqrt (by rw [hG2eq]; exact hS4))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Hbound*Sbound) := by rw [Real.sqrt_mul hbound0 Sbound]

#print axioms finite_mixture_integral_cauchy
#print axioms posterior_component_square_score_bound

end TriGauss
end
end Landau.Sharp
