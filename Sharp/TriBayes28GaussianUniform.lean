module
public import Sharp.TriBayes28GaussianRegular
public import Sharp.TriBayes28UniformDomination
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology Set
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace TriBayes

/-- Matrix inversion is continuous along a continuous positive-definite
Gaussian covariance path.  The proof uses the determinant/adjugate formula,
so no uniform ellipticity constant is assumed. -/
theorem continuous_covariance_inverse3 {K : Set ℝ}
    (Q : ℝ → TriGauss.Mat) (hQ : ContinuousOn Q K)
    (hpos : ∀ t ∈ K, (Q t).PosDef) :
    ContinuousOn (fun t => (Q t)⁻¹) K := by
  intro t ht
  have hdet : 0 < (Q t).det := (hpos t ht).det_pos
  have hdetc : ContinuousWithinAt (fun u => (Q u).det) K t :=
    (continuous_id.matrix_det.continuousAt).comp_continuousWithinAt (hQ t ht)
  have hadjc : ContinuousWithinAt (fun u => (Q u).adjugate) K t :=
    (continuous_id.matrix_adjugate.continuousAt).comp_continuousWithinAt (hQ t ht)
  have hinvc : ContinuousWithinAt (fun u => Ring.inverse ((Q u).det)) K t := by
    rw [Ring.inverse_eq_inv']
    exact hdetc.inv₀ hdet.ne'
  have heq : (fun u => (Q u)⁻¹) =
      fun u => Ring.inverse ((Q u).det) • (Q u).adjugate := by
    funext u
    exact Matrix.inv_def (Q u)
  rw [heq]
  exact hinvc.smul hadjc

private theorem unit_sphere_compact3 : IsCompact {z : Point3 | r2 z = 1} := by
  let box : Set Point3 := {z | ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1}
  have hb : IsCompact box := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hs : IsClosed {z : Point3 | r2 z = 1} := by
    apply isClosed_eq
    · unfold r2
      fun_prop
    · exact continuous_const
  have hsub : {z : Point3 | r2 z = 1} ⊆ box := by
    intro z hz i
    have hi : z i ^ 2 ≤ r2 z := by
      unfold r2
      exact Finset.single_le_sum (fun k hk => sq_nonneg (z k)) (Finset.mem_univ i)
    rw [hz] at hi
    constructor <;> nlinarith
  exact hb.of_isClosed_subset hs hsub

/-- On a compact parameter interval, positive-definite covariance paths have
one uniform inverse-quadratic lower bound.  Positivity is required only on
that interval; compactness supplies the bound. -/
private theorem covariance_path_uniform_coercive_each3 {K : Set ℝ}
    (hK : IsCompact K) (Q : ℝ → TriGauss.Mat)
    (hQ : ContinuousOn Q K) (hpos : ∀ t ∈ K, (Q t).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ K, ∀ z : Point3,
      c * r2 z ≤ vdot z ((Q t)⁻¹ *ᵥ z) := by
  let sphere : Set Point3 := {z | r2 z = 1}
  let domain : Set (ℝ × Point3) := K ×ˢ sphere
  have hdom : IsCompact domain := hK.prod unit_sphere_compact3
  have hInv : ContinuousOn (fun t => (Q t)⁻¹) K :=
    continuous_covariance_inverse3 Q hQ hpos
  let q : ℝ × Point3 → ℝ := fun p => vdot p.2 ((Q p.1)⁻¹ *ᵥ p.2)
  have hInvDom : ContinuousOn (fun p : ℝ × Point3 => (Q p.1)⁻¹) domain := by
    exact hInv.comp continuousOn_fst (fun p hp => hp.1)
  have hvec : ContinuousOn (fun p : ℝ × Point3 => (Q p.1)⁻¹ *ᵥ p.2) domain := by
    have hp : ContinuousOn (fun p : ℝ × Point3 => ((Q p.1)⁻¹, p.2)) domain :=
      hInvDom.prodMk continuousOn_snd
    have hm : Continuous (fun p : TriGauss.Mat × Point3 => p.1 *ᵥ p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hm.comp_continuousOn hp
  have hqcont : ContinuousOn q domain := by
    have hp : ContinuousOn (fun p : ℝ × Point3 => (p.2, (Q p.1)⁻¹ *ᵥ p.2)) domain :=
      continuousOn_snd.prodMk hvec
    have hd : Continuous (fun p : Point3 × Point3 => dot3 p.1 p.2) := by
      dsimp [dot3]
      fun_prop
    exact hd.comp_continuousOn hp
  have hqpos : ∀ p ∈ domain, 0 < q p := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      simp [sphere, r2] at hz
    have hp := (hpos t ht).inv.dotProduct_mulVec_pos hz0
    simpa [q, vdot, dotProduct] using hp
  obtain ⟨c,hc,hcb⟩ := hdom.exists_forall_le' hqcont hqpos
  refine ⟨c,hc,fun t ht z => ?_⟩
  by_cases hz0 : z = 0
  · subst z
    simp [r2, vdot]
  · have hnorm : 0 < r2 z := by
      have hnonneg := r2_nonneg z
      by_contra hnot
      have hz2 : r2 z = 0 := le_antisymm (by linarith) hnonneg
      have hcoord : ∀ j, z j = 0 := by
        intro j
        have hj : z j ^ 2 ≤ r2 z := by
          unfold r2
          exact Finset.single_le_sum (fun k hk => sq_nonneg (z k)) (Finset.mem_univ j)
        rw [hz2] at hj
        nlinarith [sq_nonneg (z j)]
      exact hz0 (funext hcoord)
    let v : Point3 := (Real.sqrt (r2 z))⁻¹ • z
    have hv : v ∈ sphere := by
      dsimp [sphere, v]
      rw [r2_smul, inv_pow, Real.sq_sqrt (le_of_lt hnorm)]
      field_simp [hnorm.ne']
    have hscale : q (t,v) = (Real.sqrt (r2 z))⁻¹ ^ 2 * q (t,z) := by
      dsimp [q,v]
      simp [vdot, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      ring
    have hqnorm : q (t,v) = q (t,z) / r2 z := by
      rw [hscale]
      have hf : (Real.sqrt (r2 z))⁻¹ ^ 2 = (r2 z)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (le_of_lt hnorm)]
      rw [hf, div_eq_mul_inv]
      ring
    have hmin := hcb (t,v) ⟨ht,hv⟩
    rw [hqnorm] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin (le_of_lt hnorm)
    have hcancel : (q (t,z) / r2 z) * r2 z = q (t,z) := by
      field_simp [hnorm.ne']
    rw [hcancel] at hmul
    simpa [q] using hmul

/-- Compactness gives a common inverse-quadratic lower bound for a finite
family of positive-definite covariance paths. -/
theorem covariance_path_uniform_coercive3 {n : ℕ} {K : Set ℝ}
    (hK : IsCompact K) (Q : ℝ → Fin n → TriGauss.Mat)
    (hQ : ∀ i, ContinuousOn (fun t => Q t i) K)
    (hpos : ∀ t ∈ K, ∀ i, (Q t i).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ K, ∀ i z,
      c * r2 z ≤ vdot z ((Q t i)⁻¹ *ᵥ z) := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    intro t ht i
    exact Fin.elim0 i
  · let ci : Fin n → ℝ := fun i => Classical.choose
      (covariance_path_uniform_coercive_each3 hK (fun t => Q t i) (hQ i)
        (fun t ht => hpos t ht i))
    have hci : ∀ i, 0 < ci i ∧ ∀ t ∈ K, ∀ z : Point3,
        ci i * r2 z ≤ vdot z ((Q t i)⁻¹ *ᵥ z) := by
      intro i
      exact Classical.choose_spec
        (covariance_path_uniform_coercive_each3 hK (fun t => Q t i) (hQ i)
          (fun t ht => hpos t ht i))
    have hfin : (Finset.univ.image ci).Nonempty := by
      have hfin' : (Finset.univ : Finset (Fin n)).Nonempty := by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      rcases hfin' with ⟨i,hi⟩
      exact ⟨ci i, Finset.mem_image_of_mem ci hi⟩
    let c := (Finset.univ.image ci).min' hfin
    have hc_mem : c ∈ Finset.univ.image ci := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hc_mem with ⟨i₀,hi₀,hc₀⟩
    have hc : 0 < c := by rw [← hc₀]; exact (hci i₀).1
    refine ⟨c,hc,fun t ht i z => ?_⟩
    have hle : c ≤ ci i := Finset.min'_le _ _ (Finset.mem_image_of_mem ci (Finset.mem_univ i))
    have hmul := mul_le_mul_of_nonneg_right hle (r2_nonneg z)
    exact hmul.trans ((hci i).2 t ht z)

private theorem covariance_path_det_uniform_lower3 {n : ℕ} {K : Set ℝ}
    (hK : IsCompact K) (Q : ℝ → Fin n → TriGauss.Mat)
    (hQ : ∀ i, ContinuousOn (fun t => Q t i) K)
    (hpos : ∀ t ∈ K, ∀ i, (Q t i).PosDef) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ K, ∀ i, d ≤ (Q t i).det := by
  classical
  by_cases hn : n = 0
  · subst n
    obtain ⟨d,hd⟩ := exists_gt (0:ℝ)
    exact ⟨d,hd,by intro t ht i; exact Fin.elim0 i⟩
  · let domain : Set (ℝ × Fin n) := K ×ˢ Set.univ
    have hdom : IsCompact domain := by
      dsimp [domain]
      have hi : IsCompact (Set.univ : Set (Fin n)) := isCompact_univ
      exact hK.prod hi
    have hdetCont : ContinuousOn (fun p : ℝ × Fin n => (Q p.1 p.2).det) domain := by
      apply continuousOn_prod_of_discrete_right.mpr
      intro i
      simpa [domain, Function.comp_def] using
        (continuous_id.matrix_det).comp_continuousOn (hQ i)
    have hdetPos : ∀ p ∈ domain, 0 < (Q p.1 p.2).det := by
      rintro ⟨t,i⟩ ⟨ht,_⟩
      exact (hpos t ht i).det_pos
    obtain ⟨d,hd,hdall⟩ := hdom.exists_forall_le' hdetCont hdetPos
    exact ⟨d,hd,fun t ht i => hdall (t,i) ⟨ht,by simp⟩⟩

private theorem gaussian_mean_radius_uniform_upper3 {n : ℕ} {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (Y : ℝ → Fin n → Point3)
    (hY : ∀ i, ContinuousOn (fun t => Y t i) K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ K, ∀ i, r2 (Y t i) ≤ R := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨0, le_rfl, ?_⟩
    intro t ht i
    exact Fin.elim0 i
  · let domain : Set (ℝ × Fin n) := K ×ˢ Set.univ
    have hdom : IsCompact domain := by
      dsimp [domain]
      have hi : IsCompact (Set.univ : Set (Fin n)) := isCompact_univ
      exact hK.prod hi
    have hne : domain.Nonempty := by
      rcases hKne with ⟨t,ht⟩
      exact ⟨(t,⟨0,by omega⟩),ht,by simp⟩
    have hr2 : Continuous (fun x : Point3 => r2 x) := by
      unfold r2
      fun_prop
    have hcont : ContinuousOn (fun p : ℝ × Fin n => r2 (Y p.1 p.2)) domain := by
      apply continuousOn_prod_of_discrete_right.mpr
      intro i
      simpa [domain, Function.comp_def] using hr2.comp_continuousOn (hY i)
    obtain ⟨p,hp,hmax⟩ := hdom.exists_isMaxOn hne hcont
    refine ⟨r2 (Y p.1 p.2), r2_nonneg _, ?_⟩
    intro t ht i
    change ∀ x ∈ domain, r2 (Y x.1 x.2) ≤ r2 (Y p.1 p.2) at hmax
    exact hmax (t,i) (by simp [domain, ht])

private theorem diagonal_jacobian_uniform_abs_bound3 {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (M : Point3) (u₀ : ℝ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ u ∈ K,
      |diagonalJacobian3 M u₀ u| ≤ J := by
  have hbase : Continuous (diagonalJacobian3 M u₀) := by
    change Continuous (fun u =>
      (1+(u-u₀)*M 0)*(1+(u-u₀)*M 1)*(1+(u-u₀)*M 2))
    fun_prop
  have hcont : ContinuousOn (fun u => |diagonalJacobian3 M u₀ u|) K :=
    hbase.abs.continuousOn
  obtain ⟨u,hu,hmax⟩ := hK.exists_isMaxOn hKne hcont
  refine ⟨|diagonalJacobian3 M u₀ u|, abs_nonneg _, ?_⟩
  change ∀ x ∈ K, |diagonalJacobian3 M u₀ x| ≤
    |diagonalJacobian3 M u₀ u| at hmax
  exact fun t ht => hmax t ht

private theorem diagonal_chart_r2_lower3 {K : Set ℝ}
    (M : Point3) (u₀ a : ℝ) (ha : 0 < a)
    (hscale : ∀ u ∈ K, ∀ j, a ≤ 1 + (u-u₀)*M j)
    (u : ℝ) (hu : u ∈ K) (X : Point3) :
    a^2 * r2 X ≤ r2 (diagonalChart3 M u₀ u X) := by
  unfold r2 diagonalChart3
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hf := hscale u hu j
  have hsq : a^2 ≤ (1+(u-u₀)*M j)^2 := by
    nlinarith [sq_nonneg (1+(u-u₀)*M j-a)]
  have hterm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (X j))
  nlinarith [hterm]

private theorem compact_finite_family_abs_bound3 {ι : Type*} [Fintype ι]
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
      have hι : IsCompact (Set.univ : Set ι) := isCompact_univ
      exact hK.prod hι
    have hne : domain.Nonempty := by
      rcases hKne with ⟨t,ht⟩
      have hι : Nonempty ι := not_isEmpty_iff.mp hi
      rcases hι with ⟨i⟩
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

theorem covariance_inverse_entry_uniform_bound3 {n : ℕ} {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (Q : ℝ → Fin n → TriGauss.Mat)
    (hQ : ∀ i, ContinuousOn (fun u => Q u i) K)
    (hpos : ∀ u ∈ K, ∀ i, (Q u i).PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ i j k,
      |((Q u i)⁻¹) j k| ≤ C := by
  classical
  let f : ℝ → Fin n × Fin 3 × Fin 3 → ℝ :=
    fun u p => ((Q u p.1)⁻¹) p.2.1 p.2.2
  have hf : ∀ p, ContinuousOn (fun u => f u p) K := by
    intro p
    rcases p with ⟨i,j,k⟩
    have hi := continuous_covariance_inverse3 (fun u => Q u i) (hQ i)
      (fun u hu => hpos u hu i)
    exact continuousOn_pi.1 (continuousOn_pi.1 hi j) k
  obtain ⟨C,hC,hbound⟩ := compact_finite_family_abs_bound3 hK hKne f hf
  refine ⟨C,hC,fun u hu i j k => ?_⟩
  exact hbound u hu (i,j,k)

private theorem coordinate_abs_le_one_add_r2_3 (X : Point3) (j : Fin 3) :
    |X j| ≤ 1+r2 X := by
  have hcoord : (X j)^2 ≤ r2 X := by
    unfold r2
    exact Finset.single_le_sum (fun i hi => sq_nonneg (X i)) (Finset.mem_univ j)
  have habs : |X j| ≤ 1+(X j)^2 := by
    nlinarith [sq_nonneg (|X j|-(1/2:ℝ)), sq_abs (X j)]
  nlinarith

private theorem diagonal_scale_uniform_abs_bound3 {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (M : Point3) (u₀ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u ∈ K, ∀ j,
      |diagonalScale3 M u₀ u j| ≤ A := by
  have hcont : ∀ j, ContinuousOn (fun u => diagonalScale3 M u₀ u j) K := by
    intro j
    change ContinuousOn (fun u => 1+(u-u₀)*M j) K
    fun_prop
  exact compact_finite_family_abs_bound3 hK hKne
    (fun u j => diagonalScale3 M u₀ u j) hcont

theorem gaussianChart_score_uniform_growth3 {n : ℕ} {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (Q : ℝ → Fin n → TriGauss.Mat) (Y : ℝ → Fin n → Point3)
    (hQ : ∀ i, ContinuousOn (fun u => Q u i) K)
    (hY : ∀ i, ContinuousOn (fun u => Y u i) K)
    (hpos : ∀ u ∈ K, ∀ i, (Q u i).PosDef)
    (M : Point3) (u₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ i X j,
      |chartScore3 (gaussianScoreFamily3 Q Y) M u₀ u i X j| ≤ C*(1+r2 X) := by
  obtain ⟨I,hI,hInv⟩ := covariance_inverse_entry_uniform_bound3 hK hKne Q hQ hpos
  obtain ⟨R,hR,hMean⟩ := gaussian_mean_radius_uniform_upper3 hK hKne Y hY
  obtain ⟨A,hA,hScale⟩ := diagonal_scale_uniform_abs_bound3 hK hKne M u₀
  let C : ℝ := A*3*I*(A+(1+R))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,fun u hu i X j => ?_⟩
  have hscore : TriGauss.score (Q u i) (Y u i) (diagonalChart3 M u₀ u X) j =
      ∑ k : Fin 3, ((Q u i)⁻¹ j k) *
        (diagonalChart3 M u₀ u X k-Y u i k) := by
    simp [TriGauss.score, Matrix.mulVec, dotProduct]
  rw [show chartScore3 (gaussianScoreFamily3 Q Y) M u₀ u i X j =
      diagonalScale3 M u₀ u j *
        TriGauss.score (Q u i) (Y u i) (diagonalChart3 M u₀ u X) j by rfl]
  rw [hscore]
  have hsum : |∑ k : Fin 3, ((Q u i)⁻¹ j k) *
        (diagonalChart3 M u₀ u X k-Y u i k)| ≤
      ∑ k : Fin 3, I*(A*(1+r2 X)+(1+R)) := by
    calc
      _ ≤ ∑ k : Fin 3, |((Q u i)⁻¹ j k) *
        (diagonalChart3 M u₀ u X k-Y u i k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 3, I*(A*(1+r2 X)+(1+R)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        have hX : |diagonalChart3 M u₀ u X k| ≤ A*|X k| := by
          change |(1+(u-u₀)*M k)*X k| ≤ A*|X k|
          rw [abs_mul]
          have hf : |1+(u-u₀)*M k| ≤ A := by
            simpa [diagonalScale3] using hScale u hu k
          exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
        have hYk : |Y u i k| ≤ 1+R := by
          have hsq : (Y u i k)^2 ≤ r2 (Y u i) := by
            unfold r2
            exact Finset.single_le_sum (fun l hl => sq_nonneg (Y u i l))
              (Finset.mem_univ k)
          have hrad := hMean u hu i
          have habs : |Y u i k| ≤ 1+(Y u i k)^2 := by
            nlinarith [sq_nonneg (|Y u i k|-(1/2:ℝ)), sq_abs (Y u i k)]
          nlinarith
        have hdiff : |diagonalChart3 M u₀ u X k-Y u i k| ≤
            A*|X k|+(1+R) := by
          calc
            _ ≤ |diagonalChart3 M u₀ u X k|+|Y u i k| := abs_sub _ _
            _ ≤ A*|X k|+(1+R) := add_le_add hX hYk
        have hcoord := coordinate_abs_le_one_add_r2_3 X k
        have hcoef := hInv u hu i j k
        have hprod : |((Q u i)⁻¹ j k)| *
            |diagonalChart3 M u₀ u X k-Y u i k| ≤
            I*(A*(1+r2 X)+(1+R)) := by
          calc
            _ ≤ I*(A*|X k|+(1+R)) :=
              mul_le_mul hcoef hdiff (abs_nonneg _) (by positivity)
            _ ≤ I*(A*(1+r2 X)+(1+R)) := by
              gcongr
        exact hprod
  have houter : |diagonalScale3 M u₀ u j| ≤ A := hScale u hu j
  calc
    |diagonalScale3 M u₀ u j *
        (∑ k : Fin 3, ((Q u i)⁻¹ j k) *
          (diagonalChart3 M u₀ u X k-Y u i k))| ≤
        A * (∑ k : Fin 3, I*(A*(1+r2 X)+(1+R))) := by
          rw [abs_mul]
          exact mul_le_mul houter hsum (abs_nonneg _) (by positivity)
    _ ≤ C*(1+r2 X) := by
      dsimp [C]
      rw [Finset.sum_const, Finset.card_fin]
      simp only [nsmul_eq_mul]
      have hx : 0 ≤ r2 X := r2_nonneg X
      have hextra : 0 ≤ A*I*3*(1+R)*r2 X := by positivity
      calc
        A*(3*(I*(A*(1+r2 X)+(1+R)))) =
            (A*3*I*(A+(1+R)))*(1+r2 X)-A*I*3*(1+R)*r2 X := by ring
        _ ≤ (A*3*I*(A+(1+R)))*(1+r2 X) := by linarith

theorem gaussianFamily_speed_uniform_growth3 {n : ℕ} {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (Q B : ℝ → Fin n → TriGauss.Mat) (Y m : ℝ → Fin n → Point3)
    (hQ : ∀ i, ContinuousOn (fun u => Q u i) K)
    (hY : ∀ i, ContinuousOn (fun u => Y u i) K)
    (hB : ∀ i, ContinuousOn (fun u => B u i) K)
    (hm : ∀ i, ContinuousOn (fun u => m u i) K)
    (hpos : ∀ u ∈ K, ∀ i, (Q u i).PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ i X,
      |TriGauss.scoreQuadratic (Q u i) (Y u i) (m u i) (B u i) X| ≤
        C*(1+r2 X)^2 := by
  classical
  let bf : ℝ → Fin n × Fin 3 × Fin 3 → ℝ :=
    fun u p => B u p.1 p.2.1 p.2.2
  have hbf : ∀ p, ContinuousOn (fun u => bf u p) K := by
    intro p
    rcases p with ⟨i,j,k⟩
    exact continuousOn_pi.1 (continuousOn_pi.1 (hB i) j) k
  obtain ⟨CB,hCB,hBentry⟩ := compact_finite_family_abs_bound3 hK hKne bf hbf
  let mf : ℝ → Fin n × Fin 3 → ℝ := fun u p => m u p.1 p.2
  have hmf : ∀ p, ContinuousOn (fun u => mf u p) K := by
    intro p
    rcases p with ⟨i,j⟩
    exact continuousOn_pi.1 (hm i) j
  obtain ⟨CM,hCM,hmentry⟩ := compact_finite_family_abs_bound3 hK hKne mf hmf
  let tf : ℝ → Fin n → ℝ := fun u i => Matrix.trace ((Q u i)⁻¹ * B u i)
  have htf : ∀ i, ContinuousOn (fun u => tf u i) K := by
    intro i
    have hInv := continuous_covariance_inverse3 (fun u => Q u i) (hQ i)
      (fun u hu => hpos u hu i)
    have hpair : ContinuousOn (fun u => ((Q u i)⁻¹,B u i)) K :=
      hInv.prodMk (hB i)
    have htrace : Continuous (fun p : TriGauss.Mat × TriGauss.Mat =>
        Matrix.trace (p.1*p.2)) := by
      fun_prop
    exact htrace.comp_continuousOn hpair
  obtain ⟨CT,hCT,htbound⟩ := compact_finite_family_abs_bound3 hK hKne tf htf
  obtain ⟨CS,hCS,hscore0⟩ := gaussianChart_score_uniform_growth3
    hK hKne Q Y hQ hY hpos (0 : Point3) 0
  let CSpeed : ℝ := 3*CM*CS + (9*CB*CS^2+CT)/2
  have hCSpeed : 0 ≤ CSpeed := by dsimp [CSpeed]; positivity
  refine ⟨CSpeed,hCSpeed,fun u hu i X => ?_⟩
  let S : Point3 := TriGauss.score (Q u i) (Y u i) X
  let BS : Point3 := B u i *ᵥ S
  have hS (j : Fin 3) : |S j| ≤ CS*(1+r2 X) := by
    have h := hscore0 u hu i X j
    have hchart : diagonalChart3 (0 : Point3) 0 u X = X := by
      ext k
      simp [diagonalChart3]
    have heq : chartScore3 (gaussianScoreFamily3 Q Y) (0 : Point3) 0 u i X j = S j := by
      simp [chartScore3, gaussianScoreFamily3, hchart, S]
    rw [heq] at h
    exact h
  have hBS (j : Fin 3) : |BS j| ≤ 3*CB*CS*(1+r2 X) := by
    have heq : BS j = ∑ k : Fin 3, B u i j k*S k := by
      simp [BS, Matrix.mulVec, dotProduct]
    rw [heq]
    calc
      |∑ k : Fin 3, B u i j k*S k| ≤
          ∑ k : Fin 3, (|B u i j k|) * (|S k|) := by
            calc
              _ ≤ ∑ k : Fin 3, |B u i j k*S k| := Finset.abs_sum_le_sum_abs _ _
              _ = _ := by simp [abs_mul]
      _ ≤ ∑ k : Fin 3, CB*(CS*(1+r2 X)) := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul (hBentry u hu (i,j,k)) (hS k) (abs_nonneg _) hCB
      _ = 3*CB*CS*(1+r2 X) := by
            rw [Finset.sum_const, Finset.card_fin]
            simp only [nsmul_eq_mul]
            ring
  have hlin : |vdot S (m u i)| ≤ 3*CM*CS*(1+r2 X) := by
    change |∑ j : Fin 3, S j*(m u i j)| ≤ _
    calc
      |∑ j : Fin 3, S j*(m u i j)| ≤
          ∑ j : Fin 3, (|S j|) * (|m u i j|) := by
            calc
              _ ≤ ∑ j : Fin 3, |S j*(m u i j)| := Finset.abs_sum_le_sum_abs _ _
              _ = _ := by simp [abs_mul]
      _ ≤ ∑ j : Fin 3, CS*(1+r2 X)*CM := by
            apply Finset.sum_le_sum
            intro j hj
            have hCSbase : 0 ≤ CS*(1+r2 X) := mul_nonneg hCS (by linarith [r2_nonneg X])
            exact mul_le_mul (hS j) (hmentry u hu (i,j)) (abs_nonneg _) hCSbase
      _ = 3*CM*CS*(1+r2 X) := by
            rw [Finset.sum_const, Finset.card_fin]
            simp only [nsmul_eq_mul]
            ring
  have hquad : |vdot S BS| ≤ 9*CB*CS^2*(1+r2 X)^2 := by
    change |∑ j : Fin 3, S j*BS j| ≤ _
    calc
      |∑ j : Fin 3, S j*BS j| ≤ ∑ j : Fin 3, (|S j|) * (|BS j|) := by
        calc
          _ ≤ ∑ j : Fin 3, |S j*BS j| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := by simp [abs_mul]
      _ ≤ ∑ j : Fin 3, CS*(1+r2 X)*(3*CB*CS*(1+r2 X)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hCSbase : 0 ≤ CS*(1+r2 X) := mul_nonneg hCS (by linarith [r2_nonneg X])
        exact mul_le_mul (hS j) (hBS j) (abs_nonneg _) hCSbase
      _ = 9*CB*CS^2*(1+r2 X)^2 := by
        rw [Finset.sum_const, Finset.card_fin]
        simp only [nsmul_eq_mul]
        ring
  have htrace : |Matrix.trace ((Q u i)⁻¹*B u i)| ≤ CT :=
    htbound u hu i
  have hbase : 1 ≤ 1+r2 X := by have h := r2_nonneg X; linarith
  have hspeed : |TriGauss.scoreQuadratic (Q u i) (Y u i)
      (m u i) (B u i) X| ≤ CS*CM*3*(1+r2 X) +
        (9*CB*CS^2*(1+r2 X)^2+CT)/2 := by
    change |vdot S (m u i) + (vdot S (B u i*ᵥ S)-
      Matrix.trace ((Q u i)⁻¹*B u i))/2| ≤ _
    calc
      _ ≤ |vdot S (m u i)| +
          |(vdot S (B u i*ᵥ S)-Matrix.trace ((Q u i)⁻¹*B u i))/2| := abs_add_le _ _
      _ ≤ CS*CM*3*(1+r2 X) +
          (9*CB*CS^2*(1+r2 X)^2+CT)/2 := by
        have hsub : |vdot S (B u i*ᵥ S)-Matrix.trace ((Q u i)⁻¹*B u i)| ≤
            |vdot S (B u i*ᵥ S)|+|Matrix.trace ((Q u i)⁻¹*B u i)| := abs_sub _ _
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
        have hlin' : |vdot S (m u i)| ≤ CS*CM*3*(1+r2 X) := by
          calc
            |vdot S (m u i)| ≤ 3*CM*CS*(1+r2 X) := hlin
            _ = CS*CM*3*(1+r2 X) := by ring
        nlinarith [hlin',hquad,htrace,hsub]
  calc
    |TriGauss.scoreQuadratic (Q u i) (Y u i) (m u i) (B u i) X| ≤
      CS*CM*3*(1+r2 X) + (9*CB*CS^2*(1+r2 X)^2+CT)/2 := hspeed
    _ ≤ CSpeed*(1+r2 X)^2 := by
      have hR : 1 ≤ (1+r2 X)^2 := by nlinarith [hbase]
      have hA : 3*CM*CS*(1+r2 X) ≤ 3*CM*CS*(1+r2 X)^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hbase]) (by positivity)
      have hA' : CS*CM*3*(1+r2 X) ≤ 3*CM*CS*(1+r2 X)^2 := by
        calc
          CS*CM*3*(1+r2 X) = 3*CM*CS*(1+r2 X) := by ring
          _ ≤ 3*CM*CS*(1+r2 X)^2 := hA
      have hD : CT ≤ CT*(1+r2 X)^2 :=
        by simpa using (mul_le_mul_of_nonneg_left hR hCT)
      dsimp [CSpeed]
      nlinarith [hA', hD]

/-- A finite Gaussian mixture has a single Gaussian envelope throughout a
compact diagonal chart.  All covariance, determinant, mean, and Jacobian
bounds are obtained from compactness; only a positive lower bound on the
three chart scale factors is supplied explicitly. -/
theorem gaussianChart_uniformEnvelope3 {n : ℕ} {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (Q : ℝ → Fin n → TriGauss.Mat) (Y : ℝ → Fin n → Point3)
    (hQ : ∀ i, ContinuousOn (fun u => Q u i) K)
    (hY : ∀ i, ContinuousOn (fun u => Y u i) K)
    (hpos : ∀ u ∈ K, ∀ i, (Q u i).PosDef)
    (M : Point3) (u₀ a : ℝ) (ha : 0 < a)
    (hscale : ∀ u ∈ K, ∀ j, a ≤ 1 + (u-u₀)*M j) :
    UniformGaussianEnvelope3 K
      (fun u i X => chartDensity3 (gaussianFamily3 Q Y) M u₀ u i X) := by
  obtain ⟨c,hc,hquad⟩ := covariance_path_uniform_coercive3 hK Q hQ hpos
  obtain ⟨d,hd,hdet⟩ := covariance_path_det_uniform_lower3 hK Q hQ hpos
  obtain ⟨R,hR,hmean⟩ := gaussian_mean_radius_uniform_upper3 hK hKne Y hY
  obtain ⟨J,hJ,hjac⟩ := diagonal_jacobian_uniform_abs_bound3 hK hKne M u₀
  let G : ℝ := gauss 1 (0 : Point3)
  let C : ℝ := J * (G / Real.sqrt d) * Real.exp (c*R/2)
  let α : ℝ := c*a^2/4
  have hG : 0 < G := gauss_pos (x := (0 : Point3)) (by norm_num)
  have hrootd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hC : 0 ≤ C := by dsimp [C,G]; positivity
  refine ⟨α,C,by dsimp [α]; positivity,hC,fun u hu i X => ?_⟩
  let Z : Point3 := diagonalChart3 M u₀ u X
  have hZlower : a^2 * r2 X ≤ r2 Z :=
    diagonal_chart_r2_lower3 M u₀ a ha hscale u hu X
  have hdisp : r2 Z/2-r2 (Y u i) ≤ r2 (Z-Y u i) := by
    have htri := Walk.r2_triangle (Z-Y u i) (Y u i)
    have heq : (Z-Y u i)+(Y u i)=Z := by ext j; simp
    rw [heq] at htri
    nlinarith [htri]
  have hquad' : c*(a^2/2*r2 X-R) ≤
      vdot (Z-Y u i) ((Q u i)⁻¹ *ᵥ (Z-Y u i)) := by
    calc
      c*(a^2/2*r2 X-R) ≤ c*(r2 Z/2-r2 (Y u i)) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        nlinarith [hZlower, hmean u hu i]
      _ ≤ c*r2 (Z-Y u i) := mul_le_mul_of_nonneg_left hdisp hc.le
      _ ≤ vdot (Z-Y u i) ((Q u i)⁻¹ *ᵥ (Z-Y u i)) := hquad u hu i (Z-Y u i)
  have hexp : Real.exp
      (-(vdot (Z-Y u i) ((Q u i)⁻¹ *ᵥ (Z-Y u i)))/2) ≤
        Real.exp (-α*r2 X+c*R/2) := by
    apply Real.exp_le_exp.mpr
    dsimp [α]
    nlinarith [hquad']
  have hrootQ : Real.sqrt d ≤ Real.sqrt ((Q u i).det) :=
    Real.sqrt_le_sqrt (hdet u hu i)
  have hrootPosQ : 0 < Real.sqrt ((Q u i).det) :=
    Real.sqrt_pos.mpr (hpos u hu i).det_pos
  have hpref : G / Real.sqrt ((Q u i).det) ≤ G / Real.sqrt d := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hG.le
    exact (inv_le_inv₀ hrootPosQ hrootd).2 hrootQ
  have hnormal : 0 < TriGauss.normal (Q u i) (Y u i) Z :=
    TriGauss.normal_pos (hpos u hu i) (Y u i) Z
  have hnormalBound : TriGauss.normal (Q u i) (Y u i) Z ≤
      (G/Real.sqrt d)*Real.exp (-α*r2 X+c*R/2) := by
    unfold TriGauss.normal
    exact mul_le_mul hpref hexp (Real.exp_nonneg _) (by positivity)
  have hbound : |diagonalJacobian3 M u₀ u *
      TriGauss.normal (Q u i) (Y u i) Z| ≤ C*Real.exp (-α*r2 X) := by
    rw [abs_mul, abs_of_pos hnormal]
    calc
      |diagonalJacobian3 M u₀ u| * TriGauss.normal (Q u i) (Y u i) Z ≤
          J * TriGauss.normal (Q u i) (Y u i) Z :=
        mul_le_mul_of_nonneg_right (hjac u hu) hnormal.le
      _ ≤ J * ((G/Real.sqrt d)*Real.exp (-α*r2 X+c*R/2)) :=
        mul_le_mul_of_nonneg_left hnormalBound hJ
      _ = C*Real.exp (-α*r2 X) := by
        dsimp [C,G]
        rw [Real.exp_add]
        ring
  change ‖diagonalJacobian3 M u₀ u *
      TriGauss.normal (Q u i) (Y u i) Z‖ ≤ _
  rw [Real.norm_eq_abs]
  exact hbound

end TriBayes
end
end Landau.Sharp
