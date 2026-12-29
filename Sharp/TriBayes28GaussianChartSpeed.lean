module
public import Sharp.TriBayes28GaussianUniform
public import Sharp.TriBayes28GaussianPath
public import Sharp.TriSpeed28Det
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology Set
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes

theorem gaussianVelocityScore_eq_scoreQuadratic3 {P B : TriGauss.Mat}
    (hP : P.PosDef) (Y m X : Point3) :
    gaussianPathSpeed3 P B Y X m 0 =
      TriGauss.scoreQuadratic P Y m B X := by
  let S : Point3 := TriGauss.score P Y X
  have hdet := TriGauss.detSpeed_eq_det_trace_inv P B hP.det_pos.ne'
  have hquad : gaussianPathQuadraticDot3 P B Y X m 0 =
      -2*vdot m S-vdot S (B*ᵥ S) := by
    have hlin : dot3 (0-m) (P⁻¹*ᵥ(X-Y)) = -vdot m S := by
      simp [dot3, vdot, S, TriGauss.score]
    have hspatial : dot3 (X-Y) ((-(P⁻¹*B*P⁻¹))*ᵥ(X-Y)) =
        -vdot S (B*ᵥ S) := by
      have hneg : (-(P⁻¹*B*P⁻¹))*ᵥ(X-Y) =
          -((P⁻¹*B*P⁻¹)*ᵥ(X-Y)) := Matrix.neg_mulVec _ _
      rw [hneg]
      rw [show dot3 (X-Y) (-((P⁻¹*B*P⁻¹)*ᵥ(X-Y))) =
          -dot3 (X-Y) ((P⁻¹*B*P⁻¹)*ᵥ(X-Y)) by simp [dot3]]
      change -vdot (X-Y) ((P⁻¹*B*P⁻¹)*ᵥ(X-Y)) =
        -vdot S (B*ᵥ S)
      rw [TriGauss.vdot_invB_quadratic P B hP (X-Y)]
      simp [S, TriGauss.score]
    dsimp [gaussianPathQuadraticDot3]
    rw [hlin, hspatial]
    ring
  have hvalue : gaussianPathSpeed3 P B Y X m 0 =
      vdot S m + (vdot S (B*ᵥ S)-Matrix.trace (P⁻¹*B))/2 := by
    dsimp [gaussianPathSpeed3]
    rw [hdet, hquad]
    field_simp [hP.det_pos.ne']
    rw [TriGauss.vdot_comm m S]
    ring
  simpa [TriGauss.scoreQuadratic, S] using hvalue

private theorem compact_finite_family_abs_bound3' {ι : Type*} [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (f : ℝ → ι → ℝ) (hf : ∀ i, ContinuousOn (fun t => f t i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ i, |f t i| ≤ C := by
  classical
  by_cases hi : IsEmpty ι
  · refine ⟨0,le_rfl,?_⟩
    intro t ht i
    exact isEmptyElim i
  · let domain : Set (ℝ × ι) := K ×ˢ Set.univ
    have hdom : IsCompact domain := by
      dsimp [domain]
      exact hK.prod isCompact_univ
    have hne : domain.Nonempty := by
      rcases hKne with ⟨t,ht⟩
      rcases (not_isEmpty_iff.mp hi) with ⟨i⟩
      exact ⟨(t,i),ht,by simp⟩
    have hcont : ContinuousOn (fun p : ℝ × ι => |f p.1 p.2|) domain := by
      apply continuousOn_prod_of_discrete_right.mpr
      intro i
      simpa [domain, Function.comp_def] using (hf i).abs
    obtain ⟨p,hp,hmax⟩ := hdom.exists_isMaxOn hne hcont
    refine ⟨|f p.1 p.2|,abs_nonneg _,?_⟩
    intro t ht i
    change ∀ x ∈ domain, |f x.1 x.2| ≤ |f p.1 p.2| at hmax
    exact hmax (t,i) (by simp [domain,ht])

private theorem gaussianChart_scale_uniform_abs_bound3 {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (M : Point3) (u₀ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u ∈ K, ∀ j,
      |diagonalScale3 M u₀ u j| ≤ A := by
  have hf : ∀ j, ContinuousOn (fun u => diagonalScale3 M u₀ u j) K := by
    intro j
    change ContinuousOn (fun u => 1+(u-u₀)*M j) K
    fun_prop
  exact compact_finite_family_abs_bound3' hK hKne
    (fun u j => diagonalScale3 M u₀ u j) hf

theorem gaussianChart_velocity_uniform_growth3 {n : ℕ} {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (Q Qdot : ℝ → Fin n → TriGauss.Mat)
    (Y Ydot : ℝ → Fin n → Point3)
    (hQ : ∀ i, ContinuousOn (fun u => Q u i) K)
    (hQdot : ∀ i, ContinuousOn (fun u => Qdot u i) K)
    (hY : ∀ i, ContinuousOn (fun u => Y u i) K)
    (hYdot : ∀ i, ContinuousOn (fun u => Ydot u i) K)
    (hpos : ∀ u ∈ K, ∀ i, (Q u i).PosDef)
    (M : Point3) (u₀ a : ℝ) (ha : 0 < a)
    (hscale : ∀ u ∈ K, ∀ j, a ≤ diagonalScale3 M u₀ u j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ i X,
      |chartVelocityScore3 (gaussianVelocityScore3 Q Qdot Y Ydot)
        (gaussianScoreFamily3 Q Y) M u₀ u i X| ≤ C*(1+r2 X)^2 := by
  obtain ⟨CT,hCT,hT⟩ := gaussianFamily_speed_uniform_growth3 hK hKne
    Q Qdot Y Ydot hQ hY hQdot hYdot hpos
  obtain ⟨CS,hCS,hS⟩ := gaussianChart_score_uniform_growth3
    hK hKne Q Y hQ hY hpos M u₀
  obtain ⟨A,hA,hAabs⟩ := gaussianChart_scale_uniform_abs_bound3 hK hKne M u₀
  let base : Point3 → ℝ := fun X => 1+r2 X
  let C : ℝ := CT*(1+A^2)^2 + ∑ k : Fin 3,
    (abs (M k)/a + (abs (M k) * CS/a))
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C,hC,fun u hu i X => ?_⟩
  let Z : Point3 := diagonalChart3 M u₀ u X
  have hX : 0 ≤ r2 X := r2_nonneg X
  have hbase : 1 ≤ base X := by dsimp [base]; linarith
  have hbaseSq : 1 ≤ (base X)^2 := by nlinarith [hbase]
  have hZ : r2 Z ≤ A^2*r2 X := by
    dsimp [Z, r2, diagonalChart3]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hs := hAabs u hu k
    have hsq : (1+(u-u₀)*M k)^2 ≤ A^2 := by
      change |1+(u-u₀)*M k| ≤ A at hs
      have hs' := abs_le.mp hs
      nlinarith [hs', hA]
    have hterm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (X k))
    nlinarith [hterm]
  have hbaseZ : 1+r2 Z ≤ (1+A^2)*base X := by
    have hA2 : 0 ≤ A^2 := sq_nonneg A
    dsimp [base]
    nlinarith [mul_nonneg hA2 hX]
  have hTbound : |gaussianVelocityScore3 Q Qdot Y Ydot u i Z| ≤
      CT*(1+r2 Z)^2 := by
    calc
      _ = |TriGauss.scoreQuadratic (Q u i) (Y u i) (Ydot u i) (Qdot u i) Z| := by
        congr 1
        exact gaussianVelocityScore_eq_scoreQuadratic3 (hpos u hu i)
          (Y u i) (Ydot u i) Z
      _ ≤ CT*(1+r2 Z)^2 := hT u hu i Z
  have hTbound' : |gaussianVelocityScore3 Q Qdot Y Ydot u i Z| ≤
      CT*(1+A^2)^2*(base X)^2 := by
    calc
      _ ≤ CT*((1+A^2)*base X)^2 := by
        have hnonneg : 0 ≤ 1+r2 Z := by
          have := r2_nonneg Z
          linarith
        exact le_trans hTbound
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hnonneg hbaseZ 2) hCT)
      _ = CT*(1+A^2)^2*(base X)^2 := by ring
  have hscore (k : Fin 3) :
      |TriGauss.score (Q u i) (Y u i) Z k| ≤ CS*base X/a := by
    have hraw : |diagonalScale3 M u₀ u k * TriGauss.score
        (Q u i) (Y u i) Z k| ≤ CS*base X := by
      simpa [chartScore3, gaussianScoreFamily3, diagonalScale3, Z] using hS u hu i X k
    have hsp : 0 < diagonalScale3 M u₀ u k := lt_of_lt_of_le ha (hscale u hu k)
    rw [abs_mul, abs_of_pos hsp] at hraw
    have hmul : a*|TriGauss.score (Q u i) (Y u i) Z k| ≤ CS*base X := by
      exact (mul_le_mul_of_nonneg_right (hscale u hu k) (abs_nonneg _)).trans hraw
    apply (le_div_iff₀ ha).2
    nlinarith [hmul]
  have hcoord (k : Fin 3) : |X k| ≤ base X := by
    have hsq : (X k)^2 ≤ r2 X := by
      unfold r2
      exact Finset.single_le_sum (fun j hj => sq_nonneg (X j)) (Finset.mem_univ k)
    have habs : |X k| ≤ 1+(X k)^2 := by
      nlinarith [sq_nonneg (|X k|-(1/2:ℝ)), sq_abs (X k)]
    dsimp [base]
    nlinarith
  have hdiv (k : Fin 3) : |M k / diagonalScale3 M u₀ u k| ≤ |M k|/a := by
    have hsp : 0 < diagonalScale3 M u₀ u k := lt_of_lt_of_le ha (hscale u hu k)
    rw [abs_div, abs_of_pos hsp]
    exact div_le_div_of_nonneg_left (abs_nonneg (M k)) ha (hscale u hu k)
  have hprod (k : Fin 3) :
      |M k*X k*TriGauss.score (Q u i) (Y u i) Z k| ≤
        (abs (M k)*CS/a)*(base X)^2 := by
    rw [abs_mul, abs_mul]
    calc
      (abs (M k))*(|X k|)*(|TriGauss.score (Q u i) (Y u i) Z k|) ≤
          (abs (M k))*base X*(|TriGauss.score (Q u i) (Y u i) Z k|) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hcoord k) (abs_nonneg _)) (abs_nonneg _)
      _ ≤ (abs (M k))*base X*(CS*base X/a) := by
            exact mul_le_mul_of_nonneg_left (hscore k) (by positivity)
      _ = (abs (M k)*CS/a)*(base X)^2 := by field_simp [ha.ne']
  have hsum : |∑ k : Fin 3,
        (M k / diagonalScale3 M u₀ u k - M k*X k*
          TriGauss.score (Q u i) (Y u i) Z k)| ≤
      (∑ k : Fin 3, (abs (M k)/a + (abs (M k)*CS/a)))*(base X)^2 := by
    calc
      _ ≤ ∑ k : Fin 3,
          |M k / diagonalScale3 M u₀ u k - M k*X k*
            TriGauss.score (Q u i) (Y u i) Z k| := by
              exact Finset.abs_sum_le_sum_abs (s := Finset.univ)
                (f := fun k => M k / diagonalScale3 M u₀ u k - M k*X k*
                  TriGauss.score (Q u i) (Y u i) Z k)
       _ ≤ ∑ k : Fin 3, (abs (M k)/a + (abs (M k)*CS/a))*(base X)^2 := by
        apply Finset.sum_le_sum
        intro k hk
        calc
          _ ≤ |M k/diagonalScale3 M u₀ u k| +
              |M k*X k*TriGauss.score (Q u i) (Y u i) Z k| := abs_sub _ _
          _ ≤ abs (M k)/a + (abs (M k)*CS/a)*(base X)^2 := add_le_add (hdiv k) (hprod k)
          _ ≤ (abs (M k)/a + (abs (M k)*CS/a))*(base X)^2 := by
            have hq : 0 ≤ abs (M k)/a := div_nonneg (abs_nonneg _) ha.le
            nlinarith [mul_nonneg hq (sub_nonneg.mpr hbaseSq)]
       _ = (∑ k : Fin 3, (abs (M k)/a + (abs (M k)*CS/a)))*(base X)^2 := by
        rw [Finset.sum_mul]
  have hfinal : |chartVelocityScore3 (gaussianVelocityScore3 Q Qdot Y Ydot)
        (gaussianScoreFamily3 Q Y) M u₀ u i X| ≤
      (CT*(1+A^2)^2 + ∑ k : Fin 3, (abs (M k)/a + (abs (M k)*CS/a)))*(base X)^2 := by
    change |gaussianVelocityScore3 Q Qdot Y Ydot u i Z +
      ∑ k : Fin 3, (M k / diagonalScale3 M u₀ u k - M k*X k*
        TriGauss.score (Q u i) (Y u i) Z k)| ≤ _
    calc
      _ ≤ |gaussianVelocityScore3 Q Qdot Y Ydot u i Z| +
          |∑ k : Fin 3, (M k / diagonalScale3 M u₀ u k - M k*X k*
            TriGauss.score (Q u i) (Y u i) Z k)| := abs_add_le _ _
      _ ≤ CT*(1+A^2)^2*(base X)^2 +
          (∑ k : Fin 3, (abs (M k)/a + (abs (M k)*CS/a)))*(base X)^2 :=
            add_le_add hTbound' hsum
      _ = _ := by ring
  simpa [C, base] using hfinal

end TriBayes
end
end Landau.Sharp
