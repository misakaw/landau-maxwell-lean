module
public import Sharp.TriGauss28PosteriorMixedCauchy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace TriGauss

/-- The square of the sum of the two transverse posterior noise coordinates
is bounded by the product of the posterior transverse second moments. -/
theorem posterior_cold_total_noise_pointwise {n : ℕ}
    (w : Fin n → ℝ) (D : Fin n → Point → ℝ)
    (H : Fin n → Point) (S : Fin n → Point → Point)
    (hentry : ∀ i X, 0 ≤ w i*D i X)
    (hpositive : ∀ X, 0 < AngleMix.density w D X)
    (X : Point) :
    (∫ i, (∑ j : Fin 2, TiltMixed.noise w D
      (fun k _ => H k (coldIndex j))
      (fun k Z => (S k Z) (coldIndex j)) i X)^2
      ∂TiltMixed.bayes w D X) ≤
      (∫ i, coldNormSq (H i) ∂TiltMixed.bayes w D X) *
      (∫ i, coldNormSq (S i X) ∂TiltMixed.bayes w D X) := by
  let ρ := TiltMixed.bayes w D X
  have hp : TiltMixed.Positive w D X := ⟨fun i => hentry i X, hpositive X⟩
  letI : IsProbabilityMeasure ρ := hp.prob
  let N : Fin 2 → Fin n → ℝ := fun j i => TiltMixed.noise w D
    (fun k _ => H k (coldIndex j))
    (fun k Z => (S k Z) (coldIndex j)) i X
  let A : Fin 2 → ℝ := fun j => ∫ i, (H i (coldIndex j))^2 ∂ρ
  let B : Fin 2 → ℝ := fun j => ∫ i, ((S i X) (coldIndex j))^2 ∂ρ
  have hA0 : ∀ j, 0 ≤ A j := by
    intro j
    exact integral_nonneg fun i => sq_nonneg _
  have hB0 : ∀ j, 0 ≤ B j := by
    intro j
    exact integral_nonneg fun i => sq_nonneg _
  have hcoord : ∀ j, (∫ i, (N j i)^2 ∂ρ) ≤ A j*B j := by
    intro j
    have hmemH : MemLp (fun i : Fin n => H i (coldIndex j)) 2 ρ := by
      dsimp [ρ, TiltMixed.bayes]
      exact TiltMixed.discrete_lp _ _
    have hmemS : MemLp (fun i : Fin n => (S i X) (coldIndex j)) 2 ρ := by
      dsimp [ρ, TiltMixed.bayes]
      exact TiltMixed.discrete_lp _ _
    have hfluct := TiltMixed.posterior hmemH hmemS
    have heq : ∀ i, N j i = TiltMixed.fluctuation ρ
        (fun k => H k (coldIndex j)) (fun k => (S k X) (coldIndex j)) i := by
      intro i
      exact hp.noise_eq (fun k _ => H k (coldIndex j))
        (fun k Z => (S k Z) (coldIndex j)) i
    have hnoiseEq : (∫ i, (N j i)^2 ∂ρ) =
        ∫ i, (TiltMixed.fluctuation ρ (fun k => H k (coldIndex j))
          (fun k => (S k X) (coldIndex j)) i)^2 ∂ρ := by
      apply integral_congr_ae
      filter_upwards [] with i
      rw [heq i]
    rw [hnoiseEq]
    simpa [A, B] using hfluct
  let n₀ : Fin n → ℝ := N 0
  let n₁ : Fin n → ℝ := N 1
  have hm₀ : MemLp n₀ 2 ρ := by
    dsimp [n₀, N, ρ, TiltMixed.bayes]
    exact TiltMixed.discrete_lp _ _
  have hm₁ : MemLp n₁ 2 ρ := by
    dsimp [n₁, N, ρ, TiltMixed.bayes]
    exact TiltMixed.discrete_lp _ _
  let I₀ := ∫ i, (n₀ i)^2 ∂ρ
  let I₁ := ∫ i, (n₁ i)^2 ∂ρ
  let C := ∫ i, n₀ i*n₁ i ∂ρ
  have hI₀ : 0 ≤ I₀ := by
    dsimp [I₀]
    exact integral_nonneg fun i => sq_nonneg _
  have hI₁ : 0 ≤ I₁ := by
    dsimp [I₁]
    exact integral_nonneg fun i => sq_nonneg _
  have hCint : Integrable (fun i => n₀ i*n₁ i) ρ := hm₀.integrable_mul hm₁
  have hC : |C| ≤ Real.sqrt I₀*Real.sqrt I₁ := by
    dsimp [C, I₀, I₁]
    exact integral_mul_cauchy_schwarz hm₀ hm₁
  have hCupper : C ≤ Real.sqrt (A 0*B 0)*Real.sqrt (A 1*B 1) := by
    calc
      C ≤ |C| := le_abs_self _
      _ ≤ Real.sqrt I₀*Real.sqrt I₁ := hC
      _ ≤ Real.sqrt (A 0*B 0)*Real.sqrt (A 1*B 1) := by
        exact mul_le_mul
          (Real.sqrt_le_sqrt (hcoord 0)) (Real.sqrt_le_sqrt (hcoord 1))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsumA : (∑ j : Fin 2, A j) = ∫ i, coldNormSq (H i) ∂ρ := by
    change (∑ j : Fin 2, ∫ i, H i (coldIndex j)^2 ∂ρ) = _
    dsimp [ρ, TiltMixed.bayes]
    rw [← integral_finsetSum Finset.univ (fun j hj =>
      (TiltMixed.discrete_lp (fun i => AngleMix.posteriorWeight w D i X)
        (fun i => H i (coldIndex j))).integrable_sq)]
    apply integral_congr_ae
    filter_upwards [] with i
    simp [coldNormSq, Fin.sum_univ_two]
  have hsumB : (∑ j : Fin 2, B j) = ∫ i, coldNormSq (S i X) ∂ρ := by
    change (∑ j : Fin 2, ∫ i, (S i X) (coldIndex j)^2 ∂ρ) = _
    dsimp [ρ, TiltMixed.bayes]
    rw [← integral_finsetSum Finset.univ (fun j hj =>
      (TiltMixed.discrete_lp (fun i => AngleMix.posteriorWeight w D i X)
        (fun i => (S i X) (coldIndex j))).integrable_sq)]
    apply integral_congr_ae
    filter_upwards [] with i
    simp [coldNormSq, Fin.sum_univ_two]
  have hN0 : Integrable (fun i => (n₀ i)^2) ρ := hm₀.integrable_sq
  have hN1 : Integrable (fun i => (n₁ i)^2) ρ := hm₁.integrable_sq
  have hscaled : Integrable (fun i => 2*(n₀ i*n₁ i)) ρ := hCint.const_mul 2
  have hinner_eq : (∫ i, (n₀ i)^2+2*(n₀ i*n₁ i) ∂ρ) =
      (∫ i, (n₀ i)^2 ∂ρ)+2*(∫ i, n₀ i*n₁ i ∂ρ) := by
    rw [integral_add hN0 hscaled, integral_const_mul]
  have hcrossBound :
      I₀ + 2*C + I₁ ≤ A 0*B 0 + 2*Real.sqrt (A 0*B 0)*Real.sqrt (A 1*B 1) + A 1*B 1 := by
    have h0 := hcoord 0
    have h1 := hcoord 1
    linarith
  have hsumRoot : Real.sqrt (A 0*B 0)+Real.sqrt (A 1*B 1) ≤
      Real.sqrt (A 0+A 1)*Real.sqrt (B 0+B 1) := by
    have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hA0 hB0
    simpa only [Fin.sum_univ_two,
      Real.sqrt_mul (hA0 0) (B 0), Real.sqrt_mul (hA0 1) (B 1)] using h
  have hmoment : (∫ i, (n₀ i+n₁ i)^2 ∂ρ) ≤ (A 0+A 1)*(B 0+B 1) := by
    have hexp : (∫ i, (n₀ i+n₁ i)^2 ∂ρ) = I₀+2*C+I₁ := by
      calc
        (∫ i, (n₀ i+n₁ i)^2 ∂ρ) =
            ((∫ i, (n₀ i)^2 ∂ρ) + 2*(∫ i, n₀ i*n₁ i ∂ρ)) +
              ∫ i, (n₁ i)^2 ∂ρ := by
          calc
            (∫ i, (n₀ i+n₁ i)^2 ∂ρ) =
                ∫ i, ((n₀ i)^2+2*(n₀ i*n₁ i))+(n₁ i)^2 ∂ρ := by
                  congr 1
                  funext i
                  ring
            _ = (∫ i, (n₀ i)^2+2*(n₀ i*n₁ i) ∂ρ)+
                  ∫ i, (n₁ i)^2 ∂ρ :=
                    integral_add (hN0.add hscaled) hN1
            _ = ((∫ i, (n₀ i)^2 ∂ρ)+2*(∫ i, n₀ i*n₁ i ∂ρ))+
                  ∫ i, (n₁ i)^2 ∂ρ := by rw [hinner_eq]
        _ = I₀+2*C+I₁ := by simp [I₀, C, I₁]
    have hroot0 : 0 ≤ Real.sqrt (A 0*B 0)+Real.sqrt (A 1*B 1) := by positivity
    have hrootpow := pow_le_pow_left₀ hroot0 hsumRoot 2
    calc
      (∫ i, (n₀ i+n₁ i)^2 ∂ρ) = I₀+2*C+I₁ := hexp
      _ ≤ A 0*B 0 + 2*Real.sqrt (A 0*B 0)*Real.sqrt (A 1*B 1) + A 1*B 1 := hcrossBound
      _ = (Real.sqrt (A 0*B 0)+Real.sqrt (A 1*B 1))^2 := by
        calc
          A 0*B 0 + 2*Real.sqrt (A 0*B 0)*Real.sqrt (A 1*B 1) + A 1*B 1 =
              (Real.sqrt (A 0*B 0))^2 +
                2*Real.sqrt (A 0*B 0)*Real.sqrt (A 1*B 1) +
                (Real.sqrt (A 1*B 1))^2 := by
                  rw [Real.sq_sqrt (mul_nonneg (hA0 0) (hB0 0)),
                    Real.sq_sqrt (mul_nonneg (hA0 1) (hB0 1))]
          _ = (Real.sqrt (A 0*B 0)+Real.sqrt (A 1*B 1))^2 := by ring
      _ ≤ (Real.sqrt (A 0+A 1)*Real.sqrt (B 0+B 1))^2 := hrootpow
      _ = (A 0+A 1)*(B 0+B 1) := by
        rw [mul_pow, Real.sq_sqrt (add_nonneg (hA0 0) (hA0 1)),
          Real.sq_sqrt (add_nonneg (hB0 0) (hB0 1))]
  rw [← hsumA, ← hsumB]
  simpa [ρ, N, n₀, n₁, Fin.sum_univ_two] using hmoment

/-- Full-space component-to-posterior Cauchy bound for the actual sum of the
two transverse noise coordinates. The two displayed fourth-moment bounds are
the only global moment inputs. -/
theorem finite_mixture_cold_total_noise_bound {n : ℕ}
    (w : Fin n → ℝ) (D : Fin n → Point → ℝ)
    (H : Fin n → Point) (S : Fin n → Point → Point)
    (Hbound Sbound : ℝ)
    (hentry : ∀ i X, 0 ≤ w i*D i X)
    (hpositive : ∀ X, 0 < AngleMix.density w D X)
    (hDcont : ∀ i, Continuous (D i))
    (hScont : ∀ i j, Continuous (fun X => (S i X) (coldIndex j)))
    (hH4I : Integrable (fun X : Point => AngleMix.numerator w D
      (fun i _ => (coldNormSq (H i))^2) X) volume)
    (hS4I : Integrable (fun X : Point => AngleMix.numerator w D
      (fun i X => (coldNormSq (S i X))^2) X) volume)
    (hH4 : (∫ X : Point, AngleMix.numerator w D
      (fun i _ => (coldNormSq (H i))^2) X) ≤ Hbound)
    (hS4 : (∫ X : Point, AngleMix.numerator w D
      (fun i X => (coldNormSq (S i X))^2) X) ≤ Sbound) :
    (∫ X : Point, AngleMix.numerator w D
      (fun i X => (∑ j : Fin 2, TiltMixed.noise w D
        (fun k _ => H k (coldIndex j))
        (fun k Z => (S k Z) (coldIndex j)) i X)^2) X) ≤
      Real.sqrt (Hbound*Sbound) := by
  let den : Point → ℝ := AngleMix.density w D
  let A : Point → ℝ := AngleMix.posterior w D (fun i _ => coldNormSq (H i))
  let B : Point → ℝ := AngleMix.posterior w D (fun i X => coldNormSq (S i X))
  let N : Fin n → Point → ℝ := fun i X => ∑ j : Fin 2, TiltMixed.noise w D
    (fun k _ => H k (coldIndex j))
    (fun k Z => (S k Z) (coldIndex j)) i X
  let F : Point → ℝ := fun X => Real.sqrt (den X)*A X
  let G : Point → ℝ := fun X => Real.sqrt (den X)*B X
  have hpos : ∀ X, TiltMixed.Positive w D X := fun X => ⟨fun i => hentry i X, hpositive X⟩
  have hdencont : Continuous den := by
    dsimp [den, AngleMix.density]
    exact continuous_finsetSum Finset.univ (fun i hi => continuous_const.mul (hDcont i))
  have hAcont : Continuous A := by
    dsimp [A]
    exact posterior_continuous hDcont (fun i => continuous_const) hpositive
  have hBcomp : ∀ i, Continuous (fun X : Point => coldNormSq (S i X)) := by
    intro i
    unfold coldNormSq
    exact continuous_finsetSum Finset.univ (fun j hj => (hScont i j).pow 2)
  have hBcont : Continuous B := by
    dsimp [B]
    exact posterior_continuous hDcont hBcomp hpositive
  have hA0 : ∀ X, 0 ≤ A X := by
    intro X
    have hp := hpos X
    change 0 ≤ AngleMix.posterior w D (fun i _ => coldNormSq (H i)) X
    rw [← hp.expect (fun i _ => coldNormSq (H i))]
    exact integral_nonneg fun i => by unfold coldNormSq; positivity
  have hB0 : ∀ X, 0 ≤ B X := by
    intro X
    have hp := hpos X
    change 0 ≤ AngleMix.posterior w D (fun i X => coldNormSq (S i X)) X
    rw [← hp.expect (fun i X => coldNormSq (S i X))]
    exact integral_nonneg fun i => by unfold coldNormSq; positivity
  have hFcont : Continuous F := by
    dsimp [F]
    exact (Real.continuous_sqrt.comp hdencont).mul hAcont
  have hGcont : Continuous G := by
    dsimp [G]
    exact (Real.continuous_sqrt.comp hdencont).mul hBcont
  have hA4post : ∀ X, A X^2 ≤
      AngleMix.posterior w D (fun i _ => (coldNormSq (H i))^2) X := by
    intro X
    have hp := hpos X
    letI : IsProbabilityMeasure (TiltMixed.bayes w D X) := hp.prob
    have hm : MemLp (fun i : Fin n => coldNormSq (H i)) 2
        (TiltMixed.bayes w D X) := by
      unfold TiltMixed.bayes
      exact TiltMixed.discrete_lp _ _
    have hj := TiltMixed.jensen (fun i : Fin n => coldNormSq (H i)) hm
    change (AngleMix.posterior w D (fun i _ => coldNormSq (H i)) X)^2 ≤
      AngleMix.posterior w D (fun i _ => (coldNormSq (H i))^2) X
    rw [← hp.expect (fun i _ => coldNormSq (H i)),
      ← hp.expect (fun i _ => (coldNormSq (H i))^2)]
    exact hj
  have hB4post : ∀ X, B X^2 ≤
      AngleMix.posterior w D (fun i X => (coldNormSq (S i X))^2) X := by
    intro X
    have hp := hpos X
    letI : IsProbabilityMeasure (TiltMixed.bayes w D X) := hp.prob
    have hm : MemLp (fun i : Fin n => coldNormSq (S i X)) 2
        (TiltMixed.bayes w D X) := by
      unfold TiltMixed.bayes
      exact TiltMixed.discrete_lp _ _
    have hj := TiltMixed.jensen (fun i : Fin n => coldNormSq (S i X)) hm
    change (AngleMix.posterior w D (fun i X => coldNormSq (S i X)) X)^2 ≤
      AngleMix.posterior w D (fun i X => (coldNormSq (S i X))^2) X
    rw [← hp.expect (fun i X => coldNormSq (S i X)),
      ← hp.expect (fun i X => (coldNormSq (S i X))^2)]
    exact hj
  have hFpoint : ∀ X, F X^2 ≤ AngleMix.numerator w D
      (fun i _ => (coldNormSq (H i))^2) X := by
    intro X
    have hD0 : 0 ≤ den X := (hpositive X).le
    calc
      F X^2 = den X*(A X)^2 := by
        dsimp [F]
        rw [mul_pow, Real.sq_sqrt hD0]
      _ ≤ den X*AngleMix.posterior w D
          (fun i _ => (coldNormSq (H i))^2) X :=
        mul_le_mul_of_nonneg_left (hA4post X) hD0
      _ = AngleMix.numerator w D (fun i _ => (coldNormSq (H i))^2) X := by
        dsimp [den, A]
        exact AngleMix.reconstruct_numerator w D
          (fun i _ => (coldNormSq (H i))^2) X (hpositive X).ne'
  have hGpoint : ∀ X, G X^2 ≤ AngleMix.numerator w D
      (fun i X => (coldNormSq (S i X))^2) X := by
    intro X
    have hD0 : 0 ≤ den X := (hpositive X).le
    calc
      G X^2 = den X*(B X)^2 := by
        dsimp [G]
        rw [mul_pow, Real.sq_sqrt hD0]
      _ ≤ den X*AngleMix.posterior w D
          (fun i X => (coldNormSq (S i X))^2) X :=
        mul_le_mul_of_nonneg_left (hB4post X) hD0
      _ = AngleMix.numerator w D (fun i X => (coldNormSq (S i X))^2) X := by
        dsimp [den, B]
        exact AngleMix.reconstruct_numerator w D
          (fun i X => (coldNormSq (S i X))^2) X (hpositive X).ne'
  have hF2I : Integrable (fun X : Point => F X^2) volume := by
    have hcont : Continuous (fun X : Point => F X^2) := hFcont.pow 2
    apply hH4I.mono' hcont.aestronglyMeasurable
    filter_upwards [] with X
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (F X))]
    exact hFpoint X
  have hG2I : Integrable (fun X : Point => G X^2) volume := by
    have hcont : Continuous (fun X : Point => G X^2) := hGcont.pow 2
    apply hS4I.mono' hcont.aestronglyMeasurable
    filter_upwards [] with X
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (G X))]
    exact hGpoint X
  have hFmem : MemLp F 2 volume :=
    (memLp_two_iff_integrable_sq hFcont.aestronglyMeasurable).2 hF2I
  have hGmem : MemLp G 2 volume :=
    (memLp_two_iff_integrable_sq hGcont.aestronglyMeasurable).2 hG2I
  have hFGI : Integrable (fun X : Point => F X*G X) volume := hFmem.integrable_mul hGmem
  have hNcont : ∀ i, Continuous (N i) := by
    intro i
    unfold N
    exact continuous_finsetSum Finset.univ (fun j hj => by
      unfold TiltMixed.noise TiltMixed.obs
      have hpS : Continuous (AngleMix.posterior w D
          (fun k X => (S k X) (coldIndex j))) :=
        posterior_continuous hDcont (fun k => hScont k j) hpositive
      have hpHS : Continuous (AngleMix.posterior w D
          (fun k X => H k (coldIndex j)*(S k X) (coldIndex j))) :=
        posterior_continuous hDcont (fun k => (continuous_const).mul (hScont k j)) hpositive
      exact (continuous_const.mul hpS.neg).add hpHS)
  have htargetCont : Continuous (AngleMix.numerator w D
      (fun i X => (N i X)^2) ) := by
    unfold AngleMix.numerator
    exact continuous_finsetSum Finset.univ (fun i hi =>
      (continuous_const.mul (hDcont i)).mul ((hNcont i).pow 2))
  have htargetPoint : ∀ X, AngleMix.numerator w D
      (fun i X => (N i X)^2) X ≤ F X*G X := by
    intro X
    have hp := hpos X
    have hc := posterior_cold_total_noise_pointwise w D H S hentry hpositive X
    have hrec := hp.numerator_eq (fun i X => (N i X)^2)
    have hc' : (∫ i, (N i X)^2 ∂TiltMixed.bayes w D X) ≤ A X*B X := by
      have hc0 : (∫ i, (N i X)^2 ∂TiltMixed.bayes w D X) ≤
          (∫ i, coldNormSq (H i) ∂TiltMixed.bayes w D X) *
            (∫ i, coldNormSq (S i X) ∂TiltMixed.bayes w D X) := by
        simpa [N] using hc
      calc
        (∫ i, (N i X)^2 ∂TiltMixed.bayes w D X) ≤
            (∫ i, coldNormSq (H i) ∂TiltMixed.bayes w D X) *
              (∫ i, coldNormSq (S i X) ∂TiltMixed.bayes w D X) := hc0
        _ = A X*B X := by
          dsimp [A, B]
          rw [hp.expect (fun i _ => coldNormSq (H i)),
            hp.expect (fun i X => coldNormSq (S i X))]
    calc
      AngleMix.numerator w D (fun i X => (N i X)^2) X = den X *
          (∫ i, (N i X)^2 ∂TiltMixed.bayes w D X) := by
            simpa [N, den] using hrec
      _ ≤ den X*(A X*B X) := by
        exact mul_le_mul_of_nonneg_left hc' (hpositive X).le
      _ = F X*G X := by
        dsimp [F, G]
        have hs : Real.sqrt (den X)*Real.sqrt (den X) = den X := by
          nlinarith [Real.sq_sqrt (hpositive X).le]
        calc
          den X*(A X*B X) =
              (Real.sqrt (den X)*Real.sqrt (den X))*(A X*B X) := by rw [hs]
          _ = (Real.sqrt (den X)*A X)*(Real.sqrt (den X)*B X) := by ring
  have htargetI : Integrable (AngleMix.numerator w D
      (fun i X => (N i X)^2)) volume := by
    have hcont : Continuous (AngleMix.numerator w D (fun i X => (N i X)^2)) := htargetCont
    apply hFGI.mono' hcont.aestronglyMeasurable
    filter_upwards [] with X
    have hn0 : 0 ≤ AngleMix.numerator w D (fun i X => (N i X)^2) X := by
      unfold AngleMix.numerator
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hentry i X) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn0]
    exact htargetPoint X
  have htargetMono : (∫ X : Point, AngleMix.numerator w D
      (fun i X => (N i X)^2) X) ≤ ∫ X : Point, F X*G X := by
    apply integral_mono_ae htargetI hFGI
    filter_upwards [] with X
    exact htargetPoint X
  have hHnonneg : 0 ≤ Hbound := by
    have hnonneg : 0 ≤ ∫ X : Point, AngleMix.numerator w D
        (fun i _ => (coldNormSq (H i))^2) X := integral_nonneg fun X => by
      unfold AngleMix.numerator
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hentry i X) (by positivity)
    exact le_trans hnonneg hH4
  have hSnonneg : 0 ≤ Sbound := by
    have hnonneg : 0 ≤ ∫ X : Point, AngleMix.numerator w D
        (fun i X => (coldNormSq (S i X))^2) X := integral_nonneg fun X => by
      unfold AngleMix.numerator
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hentry i X) (by positivity)
    exact le_trans hnonneg hS4
  have hFbound : (∫ X : Point, F X^2) ≤ Hbound := by
    exact le_trans (integral_mono_ae hF2I hH4I (ae_of_all _ hFpoint)) hH4
  have hGbound : (∫ X : Point, G X^2) ≤ Sbound := by
    exact le_trans (integral_mono_ae hG2I hS4I (ae_of_all _ hGpoint)) hS4
  calc
    (∫ X : Point, AngleMix.numerator w D (fun i X => (N i X)^2) X) ≤
        ∫ X : Point, F X*G X := htargetMono
    _ ≤ Real.sqrt (∫ X : Point, F X^2)*Real.sqrt (∫ X : Point, G X^2) :=
      le_trans (le_abs_self _) (integral_mul_cauchy_schwarz hFmem hGmem)
    _ ≤ Real.sqrt Hbound*Real.sqrt Sbound := by
      exact mul_le_mul (Real.sqrt_le_sqrt hFbound) (Real.sqrt_le_sqrt hGbound)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Hbound*Sbound) := by rw [Real.sqrt_mul hHnonneg Sbound]

/-- Actual three-dimensional Gaussian-mixture estimate for the *sum* of the
two transverse noise coordinates. It allows the latent transverse displacement
to vanish and has no added integrability assumptions. -/
theorem gaussian_cold_total_noise_bound_56_14 {n : ℕ}
    (P : Fin n → Mat) (Y H : Fin n → Point) (w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (hw : ∀ i, 0 ≤ w i)
    (hwSum : ∑ i, w i = 1) (h : ℝ) (hh : 0 ≤ h)
    (hH4 : ∑ i, w i*(coldNormSq (H i))^2 ≤ 56*h^2)
    (htrace : ∑ i, w i*(coldTraceInv (P i))^2 ≤ 14/3) :
    (∫ X : Point, AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i X => (∑ j : Fin 2, TiltMixed.noise w
        (fun k Z => normal (P k) (Y k) Z)
        (fun k _ => H k (coldIndex j))
        (fun k Z => score (P k) (Y k) Z (coldIndex j)) i X)^2) X) ≤ 28*h := by
  let D : Fin n → Point → ℝ := fun i X => normal (P i) (Y i) X
  let FH : Fin n → Point → ℝ := fun i _ => (coldNormSq (H i))^2
  let FS : Fin n → Point → ℝ := fun i X => (coldNormSq (score (P i) (Y i) X))^2
  have hpositive := gaussian_mixture_density_pos P Y w hP hw hwSum
  have hHcomp : ∀ i, Integrable (fun X : Point => D i X*FH i X) volume := by
    intro i
    have hm := (normal_integrable (hP i) (Y i)).const_mul ((coldNormSq (H i))^2)
    apply hm.congr
    filter_upwards [] with X
    simp [D, FH, mul_comm]
  have hHnum := integral_numerator_sum w D FH hHcomp
  have hH4I : Integrable (fun X : Point => AngleMix.numerator w D FH X) volume := hHnum.1
  have hH4val : (∫ X : Point, AngleMix.numerator w D FH X) =
      ∑ i, w i*(coldNormSq (H i))^2 := by
    rw [hHnum.2]
    apply Finset.sum_congr rfl
    intro i hi
    have hmass := normal_integral (hP i) (Y i)
    calc
      w i*(∫ X : Point, D i X*FH i X) =
          w i*((coldNormSq (H i))^2*(∫ X : Point, D i X)) := by
            congr 1
            rw [show (fun X : Point => D i X*FH i X) =
              fun X => (coldNormSq (H i))^2*D i X by funext X; simp [D, FH, mul_comm]]
            rw [integral_const_mul]
      _ = w i*(coldNormSq (H i))^2 := by simp [D, hmass]
  have hH4bound : (∫ X : Point, AngleMix.numerator w D FH X) ≤ 56*h^2 := by
    rw [hH4val]
    exact hH4
  have hScomp : ∀ i, Integrable (fun X : Point => D i X*FS i X) volume := by
    intro i
    have hm := gaussian_cold_score_fourth_mean (hP i) (Y i)
    have heq : (fun X : Point => D i X*FS i X) =
        fun X : Point => (coldNormSq (score (P i) (Y i) X))^2 * normal (P i) (Y i) X := by
      funext X
      simp [D, FS, mul_comm]
    rw [heq]
    exact hm.integrable
  have hSnum := integral_numerator_sum w D FS hScomp
  have hS4I : Integrable (fun X : Point => AngleMix.numerator w D FS X) volume := hSnum.1
  have hS4bound : (∫ X : Point, AngleMix.numerator w D FS X) ≤ 14 := by
    rw [hSnum.2]
    calc
      (∑ i, w i*(∫ X : Point, D i X*FS i X)) ≤
          ∑ i, w i*(3*(coldTraceInv (P i))^2) := by
            apply Finset.sum_le_sum
            intro i hi
            have hsingle := gaussian_cold_score_fourth_bound (hP i) (Y i)
            have hEq : (∫ X : Point, D i X*FS i X) =
                ∫ X : Point, normal (P i) (Y i) X*
                  (coldNormSq (score (P i) (Y i) X))^2 := by
              apply integral_congr_ae
              filter_upwards [] with X
              simp [D, FS]
            rw [hEq]
            exact mul_le_mul_of_nonneg_left hsingle (hw i)
      _ = 3*(∑ i, w i*(coldTraceInv (P i))^2) := by
            rw [Finset.mul_sum]
            congr 1
            ext i
            ring
      _ ≤ 14 := by nlinarith [htrace]
  have hentry : ∀ i X, 0 ≤ w i*D i X := by
    intro i X
    exact mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le
  have hDcont : ∀ i, Continuous (D i) := fun i =>
    (normal_smooth (P i) (Y i)).continuous
  have hScont : ∀ i j, Continuous (fun X : Point => (score (P i) (Y i) X) (coldIndex j)) := by
    intro i j
    change Continuous (fun X : Point => ((P i)⁻¹ *ᵥ (X-Y i)) (coldIndex j))
    fun_prop
  have hmain := finite_mixture_cold_total_noise_bound w D H
    (fun i X => score (P i) (Y i) X) (56*h^2) 14
    hentry hpositive hDcont hScont hH4I hS4I hH4bound hS4bound
  have hs : Real.sqrt ((56*h^2)*14) = 28*h := by
    calc
      Real.sqrt ((56*h^2)*14) = Real.sqrt ((28*h)^2) := by congr 1; ring
      _ = 28*h := Real.sqrt_sq (by positivity)
  simpa [D, FH, FS, hs] using hmain

end TriGauss
end
end Landau.Sharp
