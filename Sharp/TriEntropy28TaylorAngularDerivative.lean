module
public import Sharp.TriEntropy28TaylorAnglePaths
public import Sharp.TriEntropy28TaylorSlopeIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TriEntropy
open TriBayes TriGauss AngleMix

theorem scoreQuadratic_smul (Q : TriGauss.Mat) (Y V : Point3) (a : ℝ) (X : Point3) :
    TriGauss.scoreQuadratic Q Y (a • V) 0 X = a*TriGauss.scoreQuadratic Q Y V 0 X := by
  simp [TriGauss.scoreQuadratic, vdot, Pi.smul_apply, smul_eq_mul,
    Matrix.zero_mulVec, Finset.mul_sum, mul_assoc, mul_comm]

theorem dot3_smul_left (u v : Point3) (a : ℝ) : dot3 (a • u) v = a*dot3 u v := by
  simp [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_left_comm, mul_comm]

theorem angularProbe_hasDerivAt (B : ℝ) (hB : 1 ≤ B)
    (Q : TriGauss.Mat) (m b c H J : Point3) (p : Point3 → Point3)
    (α β θ : ℝ) (hQ : Q.PosDef) (hQc : MatCap B Q) (hQic : MatCap B Q⁻¹)
    (hm : VecCap B m) (hb : VecCap B b) (hc : VecCap B c)
    (hH : VecCap B H) (hJ : VecCap B J) (hp : ObsCap B p)
    (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1) :
    HasDerivAt (angularProbe Q m b c H J p α β) (angularSlope Q m b c H J p α β θ) θ := by
  obtain ⟨hYcap,hYdcap,hYddcap,hHcap,hHdcap,hHddcap⟩ := anglePaths_caps hB hm hb hc hH hJ hα hβ
  have hB3 : 1 ≤ 3*B := by linarith
  have hQ3 : MatCap (3*B) Q := by
    intro i j
    exact (hQc i j).trans (by linarith)
  have hQi3 : MatCap (3*B) Q⁻¹ := by
    intro i j
    exact (hQic i j).trans (by linarith)
  have hp3 : ObsCap (3*B) p := by
    refine ⟨hp.1, ?_⟩
    intro X j
    have hR : 0 ≤ 1+r2 X := by linarith [r2_nonneg X]
    have hmul := mul_le_mul_of_nonneg_right (by linarith : B ≤ 3*B) hR
    exact (hp.2 X j).trans (by nlinarith)
  have hpj : ∀ j, Continuous (fun X : Point3 => p X j) := hp3.1
  have hY : ∀ t, TriGauss.HasPointDerivAt (angularMeanPath m b c β)
      (angularMeanVelocity b c β t) t := fun t => angleMean_hasPointDeriv m b c β t
  have hHpath : ∀ t, TriGauss.HasPointDerivAt (angularTestPath H J α)
      (angularTestVelocity H J α t) t := fun t => angleTest_hasPointDeriv H J α t
  have hRaw := probePath_integral_hasDerivAt (3*B) hB3 Q
    (angularMeanPath m b c β) (angularMeanVelocity b c β)
    (angularTestPath H J α) (angularTestVelocity H J α) p θ hQ hQ3 hQi3
    hYcap hYdcap hHcap hHdcap hp3 hY hHpath
  have hfun : (fun t => ∫ X, probePathIntegrand Q
      (angularMeanPath m b c β) (angularTestPath H J α) p t X) =
      angularProbe Q m b c H J p α β := by
    funext t
    simp [angularProbe, probe, probePathIntegrand, angularMeanPath,
      angularTestPath]
  have hder : (fun t => ∫ X, probePathIntegrandSlope Q
      (angularMeanPath m b c β) (angularMeanVelocity b c β)
      (angularTestPath H J α) (angularTestVelocity H J α) p t X) =
      angularSlope Q m b c H J p α β := by
    funext t
    unfold angularSlope response probe
    have henv := normal_uniform (B:=3*B) hB3
    obtain ⟨A,a,hA,ha,hnormal⟩ := henv
    let Yt := angularMeanPath m b c β t
    let Vt := crossTest b c (β*t)
    let Ht := crossTest H J (α*t)
    let Rt := rotateTest H J (α*t)
    have hVcap : VecCap (3*B) Vt := by
      intro j
      have hh := crossTest_cap (by linarith) hb hc (β*t) j
      nlinarith [hB, hh]
    have hV (X : Point3) : |TriGauss.scoreQuadratic Q Yt Vt 0 X| ≤
        (9*(3*B)^2*(3*B+1))*(1+r2 X) := by
      have hs := score_coordinate_uniform_bound hB3 Q Yt X hQi3 (hYcap t)
      have hv := dot3_one_side_growth_bound (C:=3*(3*B)*(3*B+1)) hB3
        (1+r2 X) Vt (fun j => TriGauss.score Q Yt X j)
        hVcap (by
          intro j; simpa using hs j)
      have hcomm : dot3 Vt (TriGauss.score Q Yt X) =
          dot3 (TriGauss.score Q Yt X) Vt := by unfold dot3; exact dotProduct_comm _ _
      rw [hcomm] at hv
      have hq : TriGauss.scoreQuadratic Q Yt Vt 0 X =
          dot3 (TriGauss.score Q Yt X) Vt := by
        simp [TriGauss.scoreQuadratic,vdot,dot3,Matrix.trace]
      rw [hq]
      calc
        |dot3 (TriGauss.score Q Yt X) Vt| ≤
            3*(3*B)*(3*(3*B)*(3*B+1))*(1+r2 X) := hv
        _ = (9*(3*B)^2*(3*B+1))*(1+r2 X) := by ring
    have hprobeInt (U : Point3) (hU : VecCap (3*B) U) :
        Integrable (fun X => TriGauss.normal Q Yt X * dot3 U (p X)) volume := by
      have hc : Continuous (fun X : Point3 => TriGauss.normal Q Yt X * dot3 U (p X)) := by
        have hn : Continuous (fun X : Point3 => TriGauss.normal Q Yt X) :=
          (TriGauss.normal_smooth Q Yt).continuous
        have hd : Continuous (fun X : Point3 => dot3 U (p X)) := by
          unfold dot3
          fun_prop
        exact hn.mul hd
      apply integrable_of_polynomial_gaussian_bound3 _ 1 a (A*(3*(3*B)^2)) ha (by positivity) hc.aestronglyMeasurable
      intro X
      rw [Real.norm_eq_abs,abs_mul]
      calc
        |TriGauss.normal Q Yt X| * |dot3 U (p X)| ≤
            (A*Real.exp (-a*r2 X))*((3*(3*B)^2)*(1+r2 X)) := by
          apply mul_le_mul
          · exact hnormal Q Yt hQ hQ3 hQi3 (hYcap t) X
          · exact dot3_growth_bound hB3 U hU p X (hp3.2 X)
          · exact abs_nonneg _
          · positivity
        _ = A*(3*(3*B)^2)*(1+r2 X)^1*Real.exp (-a*r2 X) := by ring
    have hrespInt : Integrable (fun X => TriGauss.normal Q Yt X *
        (TriGauss.scoreQuadratic Q Yt Vt 0 X * dot3 Ht (p X))) volume := by
      have hc : Continuous (fun X : Point3 => TriGauss.normal Q Yt X *
          (TriGauss.scoreQuadratic Q Yt Vt 0 X * dot3 Ht (p X))) := by
        have hn : Continuous (fun X : Point3 => TriGauss.normal Q Yt X) :=
          (TriGauss.normal_smooth Q Yt).continuous
        have hs : Continuous (fun X : Point3 => TriGauss.scoreQuadratic Q Yt Vt 0 X) := by
          fun_prop [TriGauss.scoreQuadratic, TriGauss.score, dot3, vdot]
        have hd : Continuous (fun X : Point3 => dot3 Ht (p X)) := by
          unfold dot3
          fun_prop
        exact hn.mul (hs.mul hd)
      apply integrable_of_polynomial_gaussian_bound3 _ 2 a
        (A*(9*(3*B)^2*(3*B+1))*(3*(3*B)^2)) ha (by positivity) hc.aestronglyMeasurable
      intro X
      have hR : 0 ≤ 1+r2 X := by linarith [r2_nonneg X]
      have hVR : 0 ≤ 9*(3*B)^2*(3*B+1)*(1+r2 X) := by positivity
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      calc
        |TriGauss.normal Q Yt X| * (|TriGauss.scoreQuadratic Q Yt Vt 0 X| * |dot3 Ht (p X)|) ≤
            (A*Real.exp (-a*r2 X))*
              ((9*(3*B)^2*(3*B+1))*(1+r2 X)*((3*(3*B)^2)*(1+r2 X))) := by
          exact mul_le_mul (hnormal Q Yt hQ hQ3 hQi3 (hYcap t) X)
            (mul_le_mul (hV X) (dot3_growth_bound hB3 Ht (hHcap t) p X (hp3.2 X))
              (abs_nonneg _) hVR)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg hA (le_of_lt (Real.exp_pos _)))
        _ = A*(9*(3*B)^2*(3*B+1))*(3*(3*B)^2)*(1+r2 X)^2*
            Real.exp (-a*r2 X) := by ring
    calc
      ∫ X, probePathIntegrandSlope Q (angularMeanPath m b c β) (angularMeanVelocity b c β)
          (angularTestPath H J α) (angularTestVelocity H J α) p t X
        = ∫ X, β*(TriGauss.normal Q Yt X *
            (TriGauss.scoreQuadratic Q Yt Vt 0 X * dot3 Ht (p X))) -
            α*(TriGauss.normal Q Yt X * dot3 Rt (p X)) := by
          apply integral_congr_ae
          filter_upwards with X
          simp only [probePathIntegrandSlope, angularMeanPath, angularMeanVelocity,
            angularTestPath, angularTestVelocity, scoreQuadratic_smul, dot3_smul_left]
          simp [Yt, Vt, Ht, Rt, angularMeanPath, angleMean, mul_comm, mul_left_comm]
          ring_nf
      _ = (∫ X, β*(TriGauss.normal Q Yt X *
            (TriGauss.scoreQuadratic Q Yt Vt 0 X * dot3 Ht (p X)))) -
            (∫ X, α*(TriGauss.normal Q Yt X * dot3 Rt (p X))) :=
        integral_sub (hrespInt.const_mul β)
          ((hprobeInt Rt (by
            intro j
            have hh := rotateTest_cap (by linarith) hH hJ (α*t) j
            nlinarith [hB, hh])).const_mul α)
      _ = β*(∫ X, TriGauss.normal Q Yt X *
            (TriGauss.scoreQuadratic Q Yt Vt 0 X * dot3 Ht (p X))) -
            α*(∫ X, TriGauss.normal Q Yt X * dot3 Rt (p X)) := by
        rw [integral_const_mul, integral_const_mul]
  have hRaw' := hRaw.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (congrFun hfun))
  exact hRaw'.congr_deriv (congrFun hder θ)

end TriEntropy
end
end Landau.Sharp
