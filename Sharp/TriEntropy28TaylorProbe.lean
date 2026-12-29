module
public import Sharp.TriEntropy28TaylorCalculus
public import Sharp.TriEntropy28Envelope
public import Sharp.TriSpeed28Path
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

def probePathIntegrand (Q : TriGauss.Mat) (Y H : ℝ → Point3)
    (p : Point3 → Point3) (θ : ℝ) (X : Point3) :=
  TriGauss.normal Q (Y θ) X * dot3 (H θ) (p X)

def probePathIntegrandSlope (Q : TriGauss.Mat) (Y Ydot H Hdot : ℝ → Point3)
    (p : Point3 → Point3) (θ : ℝ) (X : Point3) :=
  TriGauss.normal Q (Y θ) X *
    (TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X * dot3 (H θ) (p X) +
      dot3 (Hdot θ) (p X))

def probePathIntegrandSecond (Q : TriGauss.Mat)
    (Y Ydot Yddot H Hdot Hddot : ℝ → Point3)
    (p : Point3 → Point3) (θ : ℝ) (X : Point3) :=
  let score := TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X
  let scoreDot := dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
    dot3 (TriGauss.score Q (Y θ) X) (Yddot θ)
  TriGauss.normal Q (Y θ) X *
    ((score^2+scoreDot)*dot3 (H θ) (p X) +
      2*score*dot3 (Hdot θ) (p X) + dot3 (Hddot θ) (p X))

theorem rotateTest_hasDerivAt (H J : Point3) (α θ : ℝ) :
    HasDerivAt (fun t => rotateTest H J (α*t))
      (α • crossTest H J (α*θ)) θ := by
  apply hasDerivAt_pi.mpr
  intro j
  have harg : HasDerivAt (fun t : ℝ => α*t) α θ := by
    simpa [mul_comm] using (hasDerivAt_id θ).const_mul α
  have hc := harg.cos
  have hs := harg.sin
  have hraw := (hc.mul_const (H j)).add (hs.mul_const (J j))
  have hfun : (fun t => rotateTest H J (α*t) j) =
      (fun t => Real.cos (α*t)*H j + Real.sin (α*t)*J j) := by
    funext t
    simp [rotateTest,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [hfun]
  have hfun2 : (fun t => Real.cos (α*t)*H j + Real.sin (α*t)*J j) =
      (fun t => Real.cos (α*t)*H j) + (fun t => Real.sin (α*t)*J j) := by
    funext t
    rfl
  have hraw2 : HasDerivAt (fun t => Real.cos (α*t)*H j + Real.sin (α*t)*J j)
      (-Real.sin (α*θ)*α*H j + Real.cos (α*θ)*α*J j) θ := by
    simpa only [hfun2] using hraw
  exact hraw2.congr_deriv (by simp [crossTest,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

theorem crossTest_hasDerivAt (H J : Point3) (α θ : ℝ) :
    HasDerivAt (fun t => crossTest H J (α*t))
      (-α • rotateTest H J (α*θ)) θ := by
  apply hasDerivAt_pi.mpr
  intro j
  have harg : HasDerivAt (fun t : ℝ => α*t) α θ := by
    simpa [mul_comm] using (hasDerivAt_id θ).const_mul α
  have hc := harg.cos
  have hs := harg.sin
  have hraw := (hs.neg.mul_const (H j)).add (hc.mul_const (J j))
  have hfun : (fun t => crossTest H J (α*t) j) =
      (fun t => -(Real.sin (α*t)*H j) + Real.cos (α*t)*J j) := by
    funext t
    simp [crossTest,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [hfun]
  have hraw2 : HasDerivAt (fun t => -(Real.sin (α*t)*H j) + Real.cos (α*t)*J j)
      (-(Real.cos (α*θ)*α)*H j + -Real.sin (α*θ)*α*J j) θ := by
    exact hraw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [neg_mul])
  exact hraw2.congr_deriv (by simp [rotateTest,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

theorem angleMean_hasDerivAt (m b c : Point3) (β θ : ℝ) :
    HasDerivAt (fun t => angleMean m b c β t)
      (β • crossTest b c (β*θ)) θ := by
  have hr := rotateTest_hasDerivAt b c β θ
  have hm : HasDerivAt (fun t => m + rotateTest b c (β*t))
      (0 + β • crossTest b c (β*θ)) θ :=
    (hasDerivAt_const θ m).add hr
  simpa [angleMean] using hm

/-- The fixed-covariance Gaussian path rule, in quadratic-score form. -/
theorem normal_mean_hasDerivAt (Q : TriGauss.Mat) (Y : ℝ → Point3)
    (V : Point3) (θ : ℝ) (X : Point3) (hQ : Q.PosDef)
    (hY : TriGauss.HasPointDerivAt Y V θ) :
    HasDerivAt (fun t => TriGauss.normal Q (Y t) X)
      (TriGauss.normal Q (Y θ) X * TriGauss.scoreQuadratic Q (Y θ) V 0 X) θ := by
  have hP : TriGauss.HasMatDerivAt (fun _ : ℝ => Q) 0 θ := by
    intro i j
    exact hasDerivAt_const θ (Q i j)
  have hd := TriGauss.normal_hasDerivAt (fun _ => Q) Y 0 V X θ hP hY hQ
  have hscore : vdot V (TriGauss.score Q (Y θ) X) =
      vdot (TriGauss.score Q (Y θ) X) V := by
    exact dotProduct_comm _ _
  simpa [TriGauss.scoreQuadratic, hscore] using hd

private theorem coord_abs_le_one_add_r2 (X : Point3) (j : Fin 3) :
    |X j| ≤ 1+r2 X := by
  have hs : (X j)^2 ≤ r2 X := by
    unfold r2
    exact Finset.single_le_sum (fun i hi => sq_nonneg (X i)) (Finset.mem_univ j)
  have ha : |X j| ≤ 1+(X j)^2 := by
    nlinarith [sq_nonneg (|X j|-(1/2:ℝ)), sq_abs (X j)]
  nlinarith

theorem score_coordinate_uniform_bound {B : ℝ} (hB : 1 ≤ B)
    (Q : TriGauss.Mat) (Y X : Point3) (hQ : TriEntropy.MatCap B Q⁻¹)
    (hY : TriEntropy.VecCap B Y) (j : Fin 3) :
    |TriGauss.score Q Y X j| ≤ 3*B*(B+1)*(1+r2 X) := by
  rw [TriGauss.score,Matrix.mulVec, dotProduct]
  calc
    |∑ k : Fin 3, (Q⁻¹ j k)*(X k-Y k)| ≤
        ∑ k : Fin 3, |(Q⁻¹ j k)*(X k-Y k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, B*((B+1)*(1+r2 X)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      have hd : |X k-Y k| ≤ (B+1)*(1+r2 X) := by
        calc
          |X k-Y k| ≤ |X k|+|Y k| := abs_sub _ _
          _ ≤ (1+r2 X)+B := add_le_add (coord_abs_le_one_add_r2 X k) (hY k)
          _ ≤ (B+1)*(1+r2 X) := by
            have hr : 1 ≤ 1+r2 X := by have := r2_nonneg X; linarith
            nlinarith [hB]
      exact mul_le_mul (hQ j k) hd (abs_nonneg _) (by positivity)
    _ = 3*B*(B+1)*(1+r2 X) := by norm_num [Fin.sum_univ_succ]; ring

theorem scoreQuadratic_path_hasDerivAt (Q : TriGauss.Mat)
    (Y Ydot V Vdot : ℝ → Point3) (θ : ℝ) (X : Point3)
    (hY : TriGauss.HasPointDerivAt Y (Ydot θ) θ)
    (hV : TriGauss.HasPointDerivAt V (Vdot θ) θ) :
    HasDerivAt (fun t => TriGauss.scoreQuadratic Q (Y t) (V t) 0 X)
      (dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (V θ) +
        dot3 (TriGauss.score Q (Y θ) X) (Vdot θ)) θ := by
  have hScore : HasDerivAt (fun t => TriGauss.score Q (Y t) X)
      (-(Q⁻¹ *ᵥ Ydot θ)) θ := by
    apply hasDerivAt_pi.mpr
    intro j
    have hs : HasDerivAt (fun t : ℝ =>
        ∑ k : Fin 3, (Q⁻¹ j k)*(X k-Y t k))
        (∑ k : Fin 3, (Q⁻¹ j k)*(-Ydot θ k)) θ := by
      apply HasDerivAt.fun_sum
      intro k hk
      exact (hY k).const_sub (X k) |>.const_mul (Q⁻¹ j k)
    have hfun : (fun t => TriGauss.score Q (Y t) X j) =
        fun t => ∑ k : Fin 3, (Q⁻¹ j k)*(X k-Y t k) := by
      funext t
      simp [TriGauss.score,Matrix.mulVec,dotProduct]
    have hderiv : (∑ k : Fin 3, (Q⁻¹ j k)*(-Ydot θ k)) =
        (-(Q⁻¹ *ᵥ Ydot θ)) j := by
      simp [Matrix.mulVec,dotProduct]
    rw [hfun]
    exact hs.congr_deriv hderiv
  have hdot := TriBayes.dot3_path_hasDerivAt
    (fun t => TriGauss.score Q (Y t) X) V (-(Q⁻¹ *ᵥ Ydot θ)) (Vdot θ)
    θ hScore (hasDerivAt_pi.mpr hV)
  have hq : TriGauss.scoreQuadratic Q (Y θ) (V θ) 0 X =
      dot3 (TriGauss.score Q (Y θ) X) (V θ) := by
    simp [TriGauss.scoreQuadratic,dot3,vdot,Matrix.trace]
  have hfun : (fun t => TriGauss.scoreQuadratic Q (Y t) (V t) 0 X) =
      (fun t => dot3 (TriGauss.score Q (Y t) X) (V t)) := by
    funext t
    simp [TriGauss.scoreQuadratic,dot3,vdot,Matrix.trace]
  rw [hfun]
  exact hdot.congr_deriv rfl

theorem probePathIntegrand_hasDerivAt (Q : TriGauss.Mat)
    (Y Ydot H Hdot : ℝ → Point3) (p : Point3 → Point3) (θ : ℝ) (X : Point3)
    (hQ : Q.PosDef) (hY : TriGauss.HasPointDerivAt Y (Ydot θ) θ)
    (hH : TriGauss.HasPointDerivAt H (Hdot θ) θ) :
    HasDerivAt (fun t => probePathIntegrand Q Y H p t X)
      (probePathIntegrandSlope Q Y Ydot H Hdot p θ X) θ := by
  have hρ := normal_mean_hasDerivAt Q Y (Ydot θ) θ X hQ hY
  have hp : HasDerivAt (fun _ : ℝ => p X) (0:Point3) θ := by
    apply hasDerivAt_pi.mpr
    intro j
    exact hasDerivAt_const θ (p X j)
  have hdot := TriBayes.dot3_path_hasDerivAt H (fun _ => p X)
    (Hdot θ) 0 θ (hasDerivAt_pi.mpr hH) hp
  have hprod := hρ.mul hdot
  have hfun : (fun t => probePathIntegrand Q Y H p t X) =
      (fun t => TriGauss.normal Q (Y t) X * dot3 (H t) (p X)) := by
    funext t
    rfl
  rw [hfun]
  apply hprod.congr_deriv
  simp [probePathIntegrandSlope,TriGauss.scoreQuadratic,vdot,Matrix.trace,dot3]
  ring

theorem probePathIntegrandSlope_hasDerivAt (Q : TriGauss.Mat)
    (Y Ydot Yddot H Hdot Hddot : ℝ → Point3)
    (p : Point3 → Point3) (θ : ℝ) (X : Point3) (hQ : Q.PosDef)
    (hY : TriGauss.HasPointDerivAt Y (Ydot θ) θ)
    (hYdot : TriGauss.HasPointDerivAt Ydot (Yddot θ) θ)
    (hH : TriGauss.HasPointDerivAt H (Hdot θ) θ)
    (hHdot : TriGauss.HasPointDerivAt Hdot (Hddot θ) θ) :
    HasDerivAt (fun t => probePathIntegrandSlope Q Y Ydot H Hdot p t X)
      (probePathIntegrandSecond Q Y Ydot Yddot H Hdot Hddot p θ X) θ := by
  have hρ := normal_mean_hasDerivAt Q Y (Ydot θ) θ X hQ hY
  have hscore := scoreQuadratic_path_hasDerivAt Q Y Ydot Ydot Yddot θ X hY hYdot
  have hp : HasDerivAt (fun _ : ℝ => p X) (0:Point3) θ := by
    apply hasDerivAt_pi.mpr
    intro j
    exact hasDerivAt_const θ (p X j)
  have hA := TriBayes.dot3_path_hasDerivAt H (fun _ => p X)
    (Hdot θ) 0 θ (hasDerivAt_pi.mpr hH) hp
  have hB := TriBayes.dot3_path_hasDerivAt Hdot (fun _ => p X)
    (Hddot θ) 0 θ (hasDerivAt_pi.mpr hHdot) hp
  have hSA := hscore.mul hA
  have hG := hSA.add hB
  have hprod := hρ.mul hG
  have hfun : (fun t => probePathIntegrandSlope Q Y Ydot H Hdot p t X) =
      (fun t => TriGauss.normal Q (Y t) X *
        (TriGauss.scoreQuadratic Q (Y t) (Ydot t) 0 X * dot3 (H t) (p X) +
          dot3 (Hdot t) (p X))) := by
    funext t
    rfl
  rw [hfun]
  apply hprod.congr_deriv
  simp [probePathIntegrandSecond,TriGauss.scoreQuadratic,vdot,Matrix.trace,dot3]
  ring

theorem dot3_growth_bound {B : ℝ} (hB : 1 ≤ B) (U : Point3)
    (hU : TriEntropy.VecCap B U) (p : Point3 → Point3) (X : Point3)
    (hp : ∀ j, |p X j| ≤ B*(1+r2 X)) :
    |dot3 U (p X)| ≤ 3*B^2*(1+r2 X) := by
  rw [dot3]
  calc
    |∑ j : Fin 3, U j * p X j| ≤ ∑ j : Fin 3, |U j*p X j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, B*(B*(1+r2 X)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (hU j) (hp j) (abs_nonneg _) (by positivity)
    _ = 3*B^2*(1+r2 X) := by norm_num [Fin.sum_univ_succ]; ring

theorem invVec_uniform_bound {B : ℝ} (hB : 1 ≤ B) (Q : TriGauss.Mat)
    (hQ : TriEntropy.MatCap B Q⁻¹) (V : Point3)
    (hV : TriEntropy.VecCap B V) (j : Fin 3) :
    |(Q⁻¹ *ᵥ V) j| ≤ 3*B^2 := by
  rw [Matrix.mulVec,dotProduct]
  calc
    |∑ k : Fin 3, (Q⁻¹ j k)*V k| ≤
        ∑ k : Fin 3, |(Q⁻¹ j k)*V k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, B*B := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul (hQ j k) (hV k) (abs_nonneg _) (by positivity)
    _ = 3*B^2 := by norm_num [Fin.sum_univ_succ]; ring

theorem dot3_one_side_growth_bound {B C : ℝ} (hB : 1 ≤ B)
    (R : ℝ) (U V : Point3) (hU : TriEntropy.VecCap B U)
    (hV : ∀ j, |V j| ≤ C*R) :
    |dot3 U V| ≤ 3*B*C*R := by
  rw [dot3]
  calc
    |∑ j : Fin 3, U j*V j| ≤ ∑ j : Fin 3, |U j*V j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, B*(C*R) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (hU j) (hV j) (abs_nonneg _) (by linarith [hB])
    _ = 3*B*C*R := by norm_num [Fin.sum_univ_succ]; ring

theorem probePathIntegrandSecond_uniform_bound {B A a : ℝ}
    (hB : 1 ≤ B) (hA : 0 ≤ A)
    (Q : TriGauss.Mat) (Y Ydot Yddot H Hdot Hddot : ℝ → Point3)
    (p : Point3 → Point3) (X : Point3) (θ : ℝ)
    (hQic : TriEntropy.MatCap B Q⁻¹)
    (hY : ∀ t, TriEntropy.VecCap B (Y t))
    (hYd : ∀ t, TriEntropy.VecCap B (Ydot t))
    (hYdd : ∀ t, TriEntropy.VecCap B (Yddot t))
    (hH : ∀ t, TriEntropy.VecCap B (H t))
    (hHd : ∀ t, TriEntropy.VecCap B (Hdot t))
    (hHdd : ∀ t, TriEntropy.VecCap B (Hddot t))
    (hp : ∀ X j, |p X j| ≤ B*(1+r2 X))
    (hnormal : ∀ t, |TriGauss.normal Q (Y t) X| ≤ A*Real.exp (-a*r2 X)) :
    |probePathIntegrandSecond Q Y Ydot Yddot H Hdot Hddot p θ X| ≤
      A*((9*B^2*(B+1))^2*(3*B^2) + 27*B^3*(3*B^2) +
        2*(9*B^2*(B+1))*(3*B^2) + 3*B^2)*
        (1+r2 X)^3*Real.exp (-a*r2 X) := by
  let R := 1+r2 X
  let CS := 9*B^2*(B+1)
  let CD := 27*B^3
  let CP := 3*B^2
  have hR : 1 ≤ R := by dsimp [R]; have := r2_nonneg X; linarith
  have hR0 : 0 ≤ R := le_trans (by norm_num) hR
  have hscore : |TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X| ≤ CS*R := by
    have hs := score_coordinate_uniform_bound hB Q (Y θ) X
      (hQic) (hY θ)
    have hv := dot3_one_side_growth_bound (C:=3*B*(B+1)) hB R (Ydot θ)
      (fun j => TriGauss.score Q (Y θ) X j) (hYd θ) (by
        intro j
        simpa [R] using hs j)
    have hcomm : dot3 (Ydot θ) (TriGauss.score Q (Y θ) X) =
        dot3 (TriGauss.score Q (Y θ) X) (Ydot θ) := by
      unfold dot3
      exact dotProduct_comm _ _
    rw [hcomm] at hv
    have hq : TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X =
        dot3 (TriGauss.score Q (Y θ) X) (Ydot θ) := by
      simp [TriGauss.scoreQuadratic,vdot,dot3,Matrix.trace]
    rw [hq]
    calc
      |dot3 (TriGauss.score Q (Y θ) X) (Ydot θ)| ≤
          3*B*(3*B*(B+1))*R := hv
      _ = CS*R := by dsimp [CS]; ring
  have hscoreDot :
      |dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
        dot3 (TriGauss.score Q (Y θ) X) (Yddot θ)| ≤ CD*R := by
    have hfirst : |dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ)| ≤ 9*B^3 := by
      rw [dot3]
      calc
        |∑ j : Fin 3, (-(Q⁻¹ *ᵥ Ydot θ)) j * Ydot θ j| ≤
            ∑ j : Fin 3, |(-(Q⁻¹ *ᵥ Ydot θ)) j * Ydot θ j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, (3*B^2)*B := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul]
          have hvj : |(-(Q⁻¹ *ᵥ Ydot θ)) j| ≤ 3*B^2 := by
            simpa [Pi.neg_apply, abs_neg] using
              invVec_uniform_bound hB Q hQic (Ydot θ) (hYd θ) j
          exact mul_le_mul hvj (hYd θ j) (abs_nonneg _) (by positivity)
        _ = 9*B^3 := by norm_num [Fin.sum_univ_succ]; ring
    have hsecond : |dot3 (TriGauss.score Q (Y θ) X) (Yddot θ)| ≤
        9*B^2*(B+1)*R := by
      rw [dot3]
      calc
        |∑ j : Fin 3, (TriGauss.score Q (Y θ) X j)*Yddot θ j| ≤
            ∑ j : Fin 3, |TriGauss.score Q (Y θ) X j*Yddot θ j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, (3*B*(B+1)*R)*B := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul]
          exact mul_le_mul (score_coordinate_uniform_bound hB Q (Y θ) X hQic (hY θ) j)
            (hYdd θ j) (abs_nonneg _) (by positivity)
        _ = 9*B^2*(B+1)*R := by norm_num [Fin.sum_univ_succ]; ring
    calc
      _ ≤ |dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ)| +
          |dot3 (TriGauss.score Q (Y θ) X) (Yddot θ)| := abs_add_le _ _
      _ ≤ 9*B^3 + 9*B^2*(B+1)*R := add_le_add hfirst hsecond
      _ ≤ CD*R := by
        have h1 : 9*B^3 ≤ 9*B^3*R := by
          nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 9*B^3)]
        have h2 : 9*B^2*(B+1)*R ≤ 18*B^3*R := by
          have hb : B+1 ≤ 2*B := by linarith [hB]
          calc
            9*B^2*(B+1)*R ≤ (9*B^2*(2*B))*R :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 9*B^2)) hR0
            _ = 18*B^3*R := by ring
        dsimp [CD]
        nlinarith [h1,h2]
  have hA : |dot3 (H θ) (p X)| ≤ CP*R := by
    simpa [CP,R] using dot3_growth_bound hB (H θ) (hH θ) p X (hp X)
  have hBdot : |dot3 (Hdot θ) (p X)| ≤ CP*R := by
    simpa [CP,R] using dot3_growth_bound hB (Hdot θ) (hHd θ) p X (hp X)
  have hC : |dot3 (Hddot θ) (p X)| ≤ CP*R := by
    simpa [CP,R] using dot3_growth_bound hB (Hddot θ) (hHdd θ) p X (hp X)
  have hbracket :
      |((TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)^2 +
          (dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
            dot3 (TriGauss.score Q (Y θ) X) (Yddot θ))) * dot3 (H θ) (p X) +
        2*TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X *
          dot3 (Hdot θ) (p X) + dot3 (Hddot θ) (p X)| ≤
      (CS^2*CP+CD*CP+2*CS*CP+CP)*R^3 := by
    calc
      _ ≤ ((|TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X|^2 +
          |dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
            dot3 (TriGauss.score Q (Y θ) X) (Yddot θ)|) *
          |dot3 (H θ) (p X)| +
          2*abs (TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)*
            |dot3 (Hdot θ) (p X)| + |dot3 (Hddot θ) (p X)|) := by
        have hsabs := abs_add_le
          ((TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)^2)
          (dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
            dot3 (TriGauss.score Q (Y θ) X) (Yddot θ))
        have hsabs' :
            |(TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)^2 +
                (dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
                  dot3 (TriGauss.score Q (Y θ) X) (Yddot θ))| ≤
              |TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X|^2 +
                |dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
                  dot3 (TriGauss.score Q (Y θ) X) (Yddot θ)| := by
          calc
            _ ≤ |(TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)^2| +
                |dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
                  dot3 (TriGauss.score Q (Y θ) X) (Yddot θ)| := hsabs
            _ = _ := by rw [abs_pow]
        have htail' : |2*TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X *
            dot3 (Hdot θ) (p X) + dot3 (Hddot θ) (p X)| ≤
            2*abs (TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)*
              |dot3 (Hdot θ) (p X)| + |dot3 (Hddot θ) (p X)| := by
          calc
            _ ≤ |2*TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X *
                dot3 (Hdot θ) (p X)| + |dot3 (Hddot θ) (p X)| := abs_add_le _ _
            _ = _ := by rw [abs_mul]; norm_num
        calc
          _ = |((TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)^2 +
              (dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
                dot3 (TriGauss.score Q (Y θ) X) (Yddot θ))) * dot3 (H θ) (p X) +
              (2*TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X *
                dot3 (Hdot θ) (p X) + dot3 (Hddot θ) (p X))| := by congr 1; ring_nf
          _ ≤ |((TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)^2 +
              (dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
                dot3 (TriGauss.score Q (Y θ) X) (Yddot θ))) * dot3 (H θ) (p X)| +
              |2*TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X *
                dot3 (Hdot θ) (p X) + dot3 (Hddot θ) (p X)| := abs_add_le _ _
          _ ≤ (|TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X|^2 +
                |dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
                  dot3 (TriGauss.score Q (Y θ) X) (Yddot θ)|) *
                |dot3 (H θ) (p X)| +
              2*abs (TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)*
                |dot3 (Hdot θ) (p X)| + |dot3 (Hddot θ) (p X)| := by
            have hfirstBound :
                |((TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)^2 +
                    (dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
                      dot3 (TriGauss.score Q (Y θ) X) (Yddot θ))) *
                    dot3 (H θ) (p X)| ≤
                  (|TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X|^2 +
                    |dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
                      dot3 (TriGauss.score Q (Y θ) X) (Yddot θ)|) *
                    |dot3 (H θ) (p X)| := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right hsabs' (abs_nonneg _)
            calc
              _ ≤ (|TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X|^2 +
                    |dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
                      dot3 (TriGauss.score Q (Y θ) X) (Yddot θ)|) *
                    |dot3 (H θ) (p X)| +
                  (2*abs (TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)*
                    |dot3 (Hdot θ) (p X)| + |dot3 (Hddot θ) (p X)|) :=
                add_le_add hfirstBound htail'
              _ = _ := by ring
      _ ≤ (CS^2*CP+CD*CP+2*CS*CP+CP)*R^3 := by
        have hs2 : |TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X|^2 ≤ (CS*R)^2 :=
          pow_le_pow_left₀ (abs_nonneg _) hscore 2
        have hbase :
            ((CS*R)^2+CD*R)*(CP*R)+2*(CS*R)*(CP*R)+CP*R ≤
              (CS^2*CP+CD*CP+2*CS*CP+CP)*R^3 := by
            have hR2 : R^2 ≤ R^3 := by
              calc R^2 = R^2*1 := by ring
              _ ≤ R^2*R := mul_le_mul_of_nonneg_left hR (sq_nonneg R)
              _ = R^3 := by ring
            have hR1 : R ≤ R^3 := by
              have hR2one : 1 ≤ R^2 := by nlinarith [hR]
              calc R = R*1 := by ring
              _ ≤ R*R^2 := mul_le_mul_of_nonneg_left hR2one hR0
              _ = R^3 := by ring
            have hmiddle : (CD*CP+2*CS*CP)*R^2 ≤
                (CD*CP+2*CS*CP)*R^3 :=
              mul_le_mul_of_nonneg_left hR2 (by positivity)
            have hlast : CP*R ≤ CP*R^3 :=
              mul_le_mul_of_nonneg_left hR1 (by positivity)
            calc
              _ = CS^2*CP*R^3 + (CD*CP+2*CS*CP)*R^2 + CP*R := by ring
              _ ≤ CS^2*CP*R^3 + (CD*CP+2*CS*CP)*R^3 + CP*R^3 := by
                nlinarith [hmiddle,hlast]
              _ = (CS^2*CP+CD*CP+2*CS*CP+CP)*R^3 := by ring
        calc
          _ ≤ ((CS*R)^2+CD*R)*(CP*R)+2*(CS*R)*(CP*R)+CP*R := by
            gcongr
          _ ≤ _ := hbase
  rw [probePathIntegrandSecond]
  rw [abs_mul]
  have hbracket' :
      |((TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)^2 +
          (dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
            dot3 (TriGauss.score Q (Y θ) X) (Yddot θ))) * dot3 (H θ) (p X) +
        2*TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X *
          dot3 (Hdot θ) (p X) + dot3 (Hddot θ) (p X)| ≤
      ((9*B^2*(B+1))^2*(3*B^2) + 27*B^3*(3*B^2) +
        2*(9*B^2*(B+1))*(3*B^2) + 3*B^2)*(1+r2 X)^3 := by
    simpa [CS,CD,CP,R] using hbracket
  calc
    |TriGauss.normal Q (Y θ) X| *
        |((TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X)^2 +
          (dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
            dot3 (TriGauss.score Q (Y θ) X) (Yddot θ))) * dot3 (H θ) (p X) +
          2*TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X *
            dot3 (Hdot θ) (p X) + dot3 (Hddot θ) (p X)| ≤
      (A*Real.exp (-a*r2 X))*
        (((9*B^2*(B+1))^2*(3*B^2) + 27*B^3*(3*B^2) +
          2*(9*B^2*(B+1))*(3*B^2) + 3*B^2)*(1+r2 X)^3) :=
      mul_le_mul (hnormal θ) hbracket' (abs_nonneg _) (by positivity)
    _ = A * ((9*B^2*(B+1))^2*(3*B^2) + 27*B^3*(3*B^2) +
        2*(9*B^2*(B+1))*(3*B^2) + 3*B^2)*(1+r2 X)^3*
        Real.exp (-a*r2 X) := by ring

end TriEntropy
end
end Landau.Sharp
