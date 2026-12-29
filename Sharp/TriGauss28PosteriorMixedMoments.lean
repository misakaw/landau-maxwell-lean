module
public import Sharp.TriGauss28PosteriorMixedApply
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

private theorem inverse_coordinate_nonneg {P : Mat} (hP : P.PosDef) (j : Fin 3) :
    0 ≤ (P⁻¹) j j := by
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
  simpa [hentry] using hquad.le

theorem hot_feedback_noise_bound {N : ℕ} {B : Draw N → Mat} {L : ℝ}
    (h : TriEntropy.Proper (chance N) B) (hL : 0 ≤ L)
    (hvar : ∀ i, (B i)⁻¹ 0 0 ≤ 69/100)
    (Y H _V : Draw N → Point3)
    (hH2 : avg N (fun i => (H i 0)^2) ≤ L)
    (hH4 : avg N (fun i => (H i 0)^4) ≤ 3*L^2) :
    (∫ X : Point3, AngleMix.numerator (chance N) (kernel B Y)
      (fun i X => (feedbackNoise3 (chance N) (kernel B Y) (hotOnly H)
        (field B Y) i X)^2) X) ≤ 69/50*L := by
  have h2 : ∑ i, chance N i*(H i 0)^2 ≤ L := by
    simpa [TriMoment.Rotation.avg] using hH2
  have h4 : ∑ i, chance N i*(H i 0)^4 ≤ 3*L^2 := by
    simpa [TriMoment.Rotation.avg] using hH4
  have hnoiseEq : ∀ i X,
      feedbackNoise3 (chance N) (TriEntropy.kernel B Y) (hotOnly H)
        (TriEntropy.field B Y) i X = TiltMixed.noise (chance N)
          (TriEntropy.kernel B Y) (fun k _ => H k 0)
          (fun k Z => (TriEntropy.field B Y k Z) 0) i X := by
    intro i X
    rw [feedbackNoise3_eq]
    have hvel : TriBayes.velocityScore3 (hotOnly H) (TriEntropy.field B Y) =
        fun k Z => H k 0*(TriEntropy.field B Y k Z) 0 := by
      funext k Z
      simp [TriBayes.velocityScore3, TriBayes.dot3, TriEntropy.hotOnly,
        Fin.sum_univ_succ]
    rw [hvel]
    simp [TriBayes.dot3, TriBayes.observedNegativeScore3,
      TriEntropy.hotOnly, TiltMixed.noise, TiltMixed.obs, Fin.sum_univ_succ]
  have hnoise : ∀ {e : ℝ}, L ≤ e → 0 < e →
      (∫ X : Point3, AngleMix.numerator (chance N) (kernel B Y)
        (fun i X => (feedbackNoise3 (chance N) (kernel B Y) (hotOnly H)
          (field B Y) i X)^2) X) ≤ 69/50*e := by
    intro e hLe he
    have hn := gaussian_axial_noise_bound B Y (fun i => H i 0) (chance N)
      h.spd 0 e he h.wt h.tot
      (by exact le_trans h2 hLe)
      (by exact le_trans h4 (by nlinarith [hL, hLe]))
      (by intro i; exact inverse_coordinate_nonneg (h.spd i) (⟨0, by omega⟩))
      (by intro i; exact hvar i)
    calc
      (∫ X : Point3, AngleMix.numerator (chance N) (TriEntropy.kernel B Y)
        (fun i X => (feedbackNoise3 (chance N) (TriEntropy.kernel B Y) (hotOnly H)
          (TriEntropy.field B Y) i X)^2) X) =
          (∫ X : Point3, AngleMix.numerator (chance N) (TriEntropy.kernel B Y)
            (fun i X => (TiltMixed.noise (chance N) (TriEntropy.kernel B Y)
              (fun k _ => H k 0) (fun k Z => (TriEntropy.field B Y k Z) 0) i X)^2) X) := by
        congr 1
        funext X
        apply Finset.sum_congr rfl
        intro i hi
        change chance N i * TriEntropy.kernel B Y i X *
          (feedbackNoise3 (chance N) (TriEntropy.kernel B Y) (hotOnly H)
            (TriEntropy.field B Y) i X)^2 = _
        rw [hnoiseEq i X]
      _ ≤ 69/50*e := by
        change (∫ X : Point, AngleMix.numerator (chance N)
          (fun i X => normal (B i) (Y i) X)
          (fun i X => (TiltMixed.noise (chance N) (fun k X => normal (B k) (Y k) X)
            (fun k _ => H k 0) (fun k X => score (B k) (Y k) X 0) i X)^2) X) ≤ 69/50*e
        exact hn
  by_cases hLpos : 0 < L
  · exact hnoise le_rfl hLpos
  · have hLzero : L = 0 := le_antisymm (not_lt.mp hLpos) hL
    have htarget : (∫ X : Point3, AngleMix.numerator (chance N) (kernel B Y)
        (fun i X => (feedbackNoise3 (chance N) (kernel B Y) (hotOnly H)
          (field B Y) i X)^2) X) ≤ 0 := by
      by_contra hnot
      have hpos : 0 < ∫ X : Point3, AngleMix.numerator (chance N) (kernel B Y)
          (fun i X => (feedbackNoise3 (chance N) (kernel B Y) (hotOnly H)
            (field B Y) i X)^2) X := lt_of_not_ge hnot
      let e : ℝ := (∫ X : Point3, AngleMix.numerator (chance N) (kernel B Y)
          (fun i X => (feedbackNoise3 (chance N) (kernel B Y) (hotOnly H)
            (field B Y) i X)^2) X)/(2*(69/50))
      have he : 0 < e := by
        dsimp [e]
        exact div_pos hpos (by norm_num)
      have hb := hnoise (by rw [hLzero]; linarith [he]) he
      rw [hLzero] at h4 h2
      have heq : (69/50)*e = (1/2)*(∫ X : Point3,
          AngleMix.numerator (chance N) (TriEntropy.kernel B Y)
            (fun i X => (feedbackNoise3 (chance N) (TriEntropy.kernel B Y)
              (hotOnly H) (TriEntropy.field B Y) i X)^2) X) := by
        dsimp [e]
        field_simp
      rw [heq] at hb
      nlinarith [hpos]
    rw [hLzero]
    linarith

theorem cold_feedback_noise_bound {N : ℕ} {B : Draw N → Mat} {s L : ℝ}
    (h : TriEntropy.Proper (chance N) B) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (htrace : avg N (fun i => (coldTraceInv (B i))^2) ≤ 14/3)
    (Y H _V : Draw N → Point3)
    (hH4 : avg N (fun i => (coldNormSq (H i))^2) ≤ 56*(s*L)^2) :
    (∫ X : Point3, AngleMix.numerator (chance N) (kernel B Y)
      (fun i X => (feedbackNoise3 (chance N) (kernel B Y) (coldOnly H)
        (field B Y) i X)^2) X) ≤ 28*(s*L) := by
  have htrace' : ∑ i, chance N i*(coldTraceInv (B i))^2 ≤ 14/3 := by
    simpa [TriMoment.Rotation.avg] using htrace
  have hH4' : ∑ i, chance N i*(coldNormSq (H i))^2 ≤ 56*(s*L)^2 := by
    simpa [TriMoment.Rotation.avg] using hH4
  have hn := gaussian_cold_total_noise_bound_56_14 B Y H (chance N)
    h.spd h.wt h.tot (s*L) (mul_nonneg hs hL) hH4' htrace'
  have hnoiseEq : ∀ i X,
      feedbackNoise3 (chance N) (TriEntropy.kernel B Y) (coldOnly H)
        (TriEntropy.field B Y) i X = ∑ j : Fin 2, TiltMixed.noise (chance N)
          (TriEntropy.kernel B Y) (fun k _ => H k (coldIndex j))
          (fun k Z => (TriEntropy.field B Y k Z) (coldIndex j)) i X := by
    intro i X
    rw [feedbackNoise3_eq]
    have hvel : TriBayes.velocityScore3 (coldOnly H) (TriEntropy.field B Y) =
        fun k Z => H k 1*(TriEntropy.field B Y k Z) 1 +
          H k 2*(TriEntropy.field B Y k Z) 2 := by
      funext k Z
      simp [TriBayes.velocityScore3, TriBayes.dot3, TriEntropy.coldOnly,
        Fin.sum_univ_succ]
    rw [hvel]
    have hpostSum : AngleMix.posterior (chance N) (TriEntropy.kernel B Y)
        (fun k Z => H k 1*(TriEntropy.field B Y k Z) 1 +
          H k 2*(TriEntropy.field B Y k Z) 2) X =
        AngleMix.posterior (chance N) (TriEntropy.kernel B Y)
          (fun k Z => H k 1*(TriEntropy.field B Y k Z) 1) X +
        AngleMix.posterior (chance N) (TriEntropy.kernel B Y)
          (fun k Z => H k 2*(TriEntropy.field B Y k Z) 2) X := by
      rw [AngleMix.posterior_eq_sum_weights, AngleMix.posterior_eq_sum_weights,
        AngleMix.posterior_eq_sum_weights]
      simp only [mul_add, Finset.sum_add_distrib]
    simp [TriBayes.dot3, TriBayes.observedNegativeScore3,
      TriEntropy.coldOnly, coldIndex, TiltMixed.noise, TiltMixed.obs,
      Fin.sum_univ_succ]
    rw [hpostSum]
    ring
  calc
    (∫ X : Point3, AngleMix.numerator (chance N) (TriEntropy.kernel B Y)
      (fun i X => (feedbackNoise3 (chance N) (TriEntropy.kernel B Y) (coldOnly H)
        (TriEntropy.field B Y) i X)^2) X) =
        (∫ X : Point3, AngleMix.numerator (chance N) (TriEntropy.kernel B Y)
          (fun i X => (∑ j : Fin 2, TiltMixed.noise (chance N) (TriEntropy.kernel B Y)
            (fun k _ => H k (coldIndex j))
            (fun k Z => (TriEntropy.field B Y k Z) (coldIndex j)) i X)^2) X) := by
      congr 1
      funext X
      apply Finset.sum_congr rfl
      intro i hi
      change chance N i * TriEntropy.kernel B Y i X *
        (feedbackNoise3 (chance N) (TriEntropy.kernel B Y) (coldOnly H)
          (TriEntropy.field B Y) i X)^2 = _
      rw [hnoiseEq i X]
    _ ≤ 28*(s*L) := by
      change (∫ X : Point, AngleMix.numerator (chance N)
        (fun i X => normal (B i) (Y i) X)
        (fun i X => (∑ j : Fin 2, TiltMixed.noise (chance N)
          (fun k Z => normal (B k) (Y k) Z) (fun k _ => H k (coldIndex j))
          (fun k Z => score (B k) (Y k) Z (coldIndex j)) i X)^2) X) ≤ 28*(s*L)
      exact hn

end TriGauss
end
end Landau.Sharp
