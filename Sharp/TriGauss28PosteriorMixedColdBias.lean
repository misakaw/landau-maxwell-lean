module
public import Sharp.TriGauss28PosteriorMixedBounds
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace TriGauss
open TriBayes TriEntropy AngleMix TriMoment TriMoment.Rotation

private theorem component_density_product_integrable {N : ℕ} {B : Draw N → Mat}
    (h : TriEntropy.Proper (chance N) B) (Y : Draw N → Point3)
    (i : Draw N) {f : Point3 → ℝ} {k : ℕ}
    (hg : TriBayes.HasPolynomialGrowth3 f k) (hfc : Continuous f) :
    Integrable (fun X : Point3 => kernel B Y i X*f X) volume := by
  have henv := gaussian_normal_hasEnvelope3 (h.spd i) (Y i)
  have hRcont : Continuous (kernel B Y i) := (normal_smooth (B i) (Y i)).continuous
  exact integrable_product_of_envelope_growth3 henv hg
    ((hRcont.mul hfc).aestronglyMeasurable)

private theorem observed_score_square_integrable {N : ℕ} {B : Draw N → Mat}
    (h : TriEntropy.Proper (chance N) B) (Y : Draw N → Point3) (j : Fin 3) :
    Integrable (fun X : Point3 => AngleMix.density (chance N) (kernel B Y) X *
      (AngleMix.posterior (chance N) (kernel B Y)
        (fun i X => (field B Y i X) j) X)^2) volume := by
  let reg := h.tang_regular Y (fun _ => 0)
    (fun i => TriEntropy.zero_symmetric i)
  have hpostGrowth : TriBayes.HasPolynomialGrowth3
      (fun X => AngleMix.posterior (chance N) (kernel B Y)
        (fun i Z => (field B Y i Z) j) X) 1 := by
    have hp : ∀ X, TiltMixed.Positive (chance N) (kernel B Y) X := by
      intro X
      exact ⟨fun i => mul_nonneg (h.wt i) (normal_pos (h.spd i) (Y i) X).le,
        h.pos Y X⟩
    exact posterior_hasPolynomialGrowth3 (chance N) (kernel B Y)
      (fun i X => (field B Y i X) j) 1 hp (fun i => reg.scoreBound i j)
  have hpostCont : Continuous (AngleMix.posterior (chance N) (kernel B Y)
      (fun i X => (field B Y i X) j)) :=
    posterior_continuous (fun i => (normal_smooth (B i) (Y i)).continuous)
      (fun i => (reg.scoreSmooth i j).continuous) (h.pos Y)
  have hSqGrowth : TriBayes.HasPolynomialGrowth3
      (fun X => (AngleMix.posterior (chance N) (kernel B Y)
        (fun i Z => (field B Y i Z) j) X)^2) 2 := by
    have hg := hpostGrowth.mul hpostGrowth
    simpa [pow_two] using hg
  have hSqCont := hpostCont.pow 2
  have hcomponent : ∀ i, Integrable (fun X : Point3 => kernel B Y i X *
      (AngleMix.posterior (chance N) (kernel B Y)
        (fun k X => (field B Y k X) j) X)^2) volume := by
    intro i
    exact component_density_product_integrable h Y i hSqGrowth hSqCont
  have hnum := integral_numerator_sum (chance N) (kernel B Y)
    (fun _ X => (AngleMix.posterior (chance N) (kernel B Y)
      (fun k X => (field B Y k X) j) X)^2) hcomponent
  have hdensity : AngleMix.numerator (chance N) (kernel B Y)
      (fun _ X => (AngleMix.posterior (chance N) (kernel B Y)
        (fun k X => (field B Y k X) j) X)^2) =
      fun X => AngleMix.density (chance N) (kernel B Y) X *
        (AngleMix.posterior (chance N) (kernel B Y)
          (fun k X => (field B Y k X) j) X)^2 := by
    funext X
    simp only [AngleMix.numerator, AngleMix.density]
    rw [Finset.sum_mul]
  rw [← hdensity]
  exact hnum.1

theorem cold_bias_score_bound {N : ℕ} {B : Draw N → Mat} {L : ℝ}
    (h : TriEntropy.Proper (chance N) B) (hL : 0 ≤ L)
    (htrace : avg N (fun i => coldTraceInv (B i)) ≤ 44/25)
    (Y H V : Draw N → Point3) (hH0 : ∀ i, H i 0 = 0)
    (hH : ∀ i, coldNormSq (H i) ≤ 2*L) :
    (∫ X : Point3, AngleMix.numerator (chance N) (kernel B Y)
      (fun i X => (dot3 (H i)
        (observedNegativeScore3 (chance N) (kernel B Y) (field B Y) X))^2) X) ≤
      88/25*L := by
  let D : Draw N → Point3 → ℝ := kernel B Y
  let S : Point3 → Point3 := observedNegativeScore3 (chance N) (kernel B Y) (field B Y)
  let F : Point3 → ℝ := AngleMix.density (chance N) (kernel B Y)
  have hk : kernel B Y = (fun i X => normal (B i) (Y i) X) := rfl
  have hS0I := observed_score_square_integrable h Y (coldIndex 0)
  have hS1I := observed_score_square_integrable h Y (coldIndex 1)
  have hpair0 := gaussian_observed_score_second_bound B Y (chance N)
    h.spd h.wt h.tot (coldIndex 0)
  have hpair1 := gaussian_observed_score_second_bound B Y (chance N)
    h.spd h.wt h.tot (coldIndex 1)
  have hsumI : Integrable (fun X : Point3 => F X*coldNormSq (S X)) volume := by
    have heq : (fun X : Point3 => F X*coldNormSq (S X)) =
        fun X => F X*(S X (coldIndex 0))^2 + F X*(S X (coldIndex 1))^2 := by
      funext X
      simp [coldNormSq, coldIndex, S]
      ring
    rw [heq]
    have hS0 : Integrable (fun X : Point3 => F X*(S X (coldIndex 0))^2) volume := by
      exact hS0I.congr (Filter.Eventually.of_forall fun X => by
        simp [F, S, observedNegativeScore3, AngleMix.density])
    have hS1 : Integrable (fun X : Point3 => F X*(S X (coldIndex 1))^2) volume := by
      exact hS1I.congr (Filter.Eventually.of_forall fun X => by
        simp [F, S, observedNegativeScore3, AngleMix.density])
    exact (hS0.add hS1).congr (Filter.Eventually.of_forall fun X => rfl)
  have hpairSum : (∫ X : Point3, F X*coldNormSq (S X)) ≤
      ∑ i, chance N i*coldTraceInv (B i) := by
    have hsum : (∫ X : Point3, F X*coldNormSq (S X)) =
        (∫ X : Point3, F X*(S X (coldIndex 0))^2) +
        (∫ X : Point3, F X*(S X (coldIndex 1))^2) := by
      have hS0 : Integrable (fun X : Point3 => F X*(S X (coldIndex 0))^2) volume := by
        simpa [F, S, observedNegativeScore3, AngleMix.density] using hS0I
      have hS1 : Integrable (fun X : Point3 => F X*(S X (coldIndex 1))^2) volume := by
        simpa [F, S, observedNegativeScore3, AngleMix.density] using hS1I
      rw [show (fun X : Point3 => F X*coldNormSq (S X)) =
        fun X => F X*(S X (coldIndex 0))^2 + F X*(S X (coldIndex 1))^2 by
          funext X; simp [coldNormSq, coldIndex]; ring]
      exact integral_add hS0 hS1
    rw [hsum]
    have htr : ∑ i, chance N i*coldTraceInv (B i) ≤ 44/25 := by
      simpa [TriMoment.Rotation.avg] using htrace
    have htrEq : (∑ i, chance N i*((B i)⁻¹ (coldIndex 0) (coldIndex 0))) +
        (∑ i, chance N i*((B i)⁻¹ (coldIndex 1) (coldIndex 1))) =
        ∑ i, chance N i*coldTraceInv (B i) := by
      calc
        _ = ∑ i, chance N i*((B i)⁻¹ (coldIndex 0) (coldIndex 0) +
            (B i)⁻¹ (coldIndex 1) (coldIndex 1)) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = ∑ i, chance N i*coldTraceInv (B i) := by simp [coldTraceInv]
    have hp0eq : (∫ X : Point, F X*(S X (coldIndex 0))^2) =
                ∫ X : Point, AngleMix.density (chance N) (fun i X => normal (B i) (Y i) X) X *
                  AngleMix.posterior (chance N) (fun i X => normal (B i) (Y i) X)
                    (fun i X => score (B i) (Y i) X (coldIndex 0)) X^2 := by
              apply integral_congr_ae
              filter_upwards [] with X
              change AngleMix.density (chance N) (kernel B Y) X *
                (observedNegativeScore3 (chance N) (kernel B Y) (field B Y) X (coldIndex 0))^2 = _
              rw [hk]
              simp [observedNegativeScore3, TriEntropy.field]
    have hp1eq : (∫ X : Point, F X*(S X (coldIndex 1))^2) =
                ∫ X : Point, AngleMix.density (chance N) (fun i X => normal (B i) (Y i) X) X *
                  AngleMix.posterior (chance N) (fun i X => normal (B i) (Y i) X)
                    (fun i X => score (B i) (Y i) X (coldIndex 1)) X^2 := by
              apply integral_congr_ae
              filter_upwards [] with X
              change AngleMix.density (chance N) (kernel B Y) X *
                (observedNegativeScore3 (chance N) (kernel B Y) (field B Y) X (coldIndex 1))^2 = _
              rw [hk]
              simp [observedNegativeScore3, TriEntropy.field]
    have hp0 : (∫ X : Point, F X*(S X (coldIndex 0))^2) ≤
        ∑ i, chance N i*(B i)⁻¹ (coldIndex 0) (coldIndex 0) := hp0eq ▸ hpair0
    have hp1 : (∫ X : Point, F X*(S X (coldIndex 1))^2) ≤
        ∑ i, chance N i*(B i)⁻¹ (coldIndex 1) (coldIndex 1) := hp1eq ▸ hpair1
    linarith [hsum, hp0, hp1, htrEq, htr]
  have hG2I := (TriGauss.Proper.bias_factors_integrable h Y H V).2.1
  have hpoint : ∀ X : Point3,
      AngleMix.numerator (chance N) D (fun i X => (dot3 (H i) (S X))^2) X ≤
        (2*L)*(F X*coldNormSq (S X)) := by
    intro X
    have hdot (i : Draw N) : (dot3 (H i) (S X))^2 ≤
        coldNormSq (H i)*coldNormSq (S X) := by
      have ha := hH0 i
      simp [dot3, coldNormSq, coldIndex, ha, Fin.sum_univ_succ]
      nlinarith [sq_nonneg (H i 1*S X 2 - H i 2*S X 1)]
    calc
      AngleMix.numerator (chance N) D (fun i X => (dot3 (H i) (S X))^2) X =
          ∑ i, chance N i*D i X*(dot3 (H i) (S X))^2 := by
            simp [AngleMix.numerator]
      _ ≤ ∑ i, chance N i*D i X*((2*L)*coldNormSq (S X)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hcoef : 0 ≤ chance N i*D i X :=
            mul_nonneg (h.wt i) (normal_pos (h.spd i) (Y i) X).le
          have hcold : 0 ≤ coldNormSq (S X) := by
            unfold coldNormSq
            positivity
          exact mul_le_mul_of_nonneg_left
            (le_trans (hdot i) (mul_le_mul_of_nonneg_right (hH i)
              hcold)) hcoef
      _ = (2*L)*(F X*coldNormSq (S X)) := by
          calc
            _ = ((2*L)*coldNormSq (S X))*(∑ i, chance N i*D i X) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = (2*L)*(F X*coldNormSq (S X)) := by
              simp [F, AngleMix.density]
              ring
  have hGnumI : Integrable (fun X : Point3 =>
      AngleMix.numerator (chance N) D (fun i X => (dot3 (H i) (S X))^2) X) volume :=
    (integral_numerator_sum (chance N) D (fun i X => (dot3 (H i) (S X))^2) hG2I).1
  have htarget : (∫ X : Point3, AngleMix.numerator (chance N) D
      (fun i X => (dot3 (H i) (S X))^2) X) ≤
      (2*L)*(∫ X : Point3, F X*coldNormSq (S X)) := by
    have hmono := integral_mono_ae hGnumI (hsumI.const_mul (2*L))
      (ae_of_all _ hpoint)
    simpa [integral_const_mul] using hmono
  have hcoef : 0 ≤ 2*L := by positivity
  have htrace' : (∑ i, chance N i*coldTraceInv (B i)) ≤ 44/25 := by
    simpa [TriMoment.Rotation.avg] using htrace
  calc
    _ ≤ (2*L)*(∫ X : Point3, F X*coldNormSq (S X)) := htarget
    _ ≤ (2*L)*(44/25) :=
      mul_le_mul_of_nonneg_left (hpairSum.trans htrace') hcoef
    _ = 88/25*L := by ring

end TriGauss
end
end Landau.Sharp
