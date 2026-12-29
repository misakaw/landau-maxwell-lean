module
public import Sharp.TriEntropy28TaylorSlopeValue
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
open TriMoment.Angular (Remainder)

theorem uniform_taylor : UniformTaylor := by
  intro B hB
  let B3 : ℝ := 3*B
  obtain ⟨A,a,hA,ha,hnormal⟩ := normal_uniform (B:=B3) (by dsimp [B3]; linarith)
  let C2 : ℝ := (9*B3^2*(B3+1))^2*(3*B3^2) + 27*B3^3*(3*B3^2) +
    2*(9*B3^2*(B3+1))*(3*B3^2) + 3*B3^2
  let ker : Point3 → ℝ := fun X => (1+r2 X)^3*Real.exp (-a*r2 X)
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  have hkerCont : Continuous ker := by dsimp [ker]; fun_prop
  have hkerInt : Integrable ker volume := by
    apply integrable_of_polynomial_gaussian_bound3 _ 3 a 1 ha (by norm_num)
      hkerCont.aestronglyMeasurable
    intro X
    have hR : 0 ≤ 1+r2 X := by linarith [r2_nonneg X]
    simp [ker, Real.norm_eq_abs, abs_of_nonneg hR]
  let K : ℝ := A*C2*(∫ X, ker X)
  have hkernel_nonneg : 0 ≤ ∫ X, ker X := integral_nonneg (fun X => by
    have hR : 0 ≤ 1+r2 X := by linarith [r2_nonneg X]
    dsimp [ker]
    positivity)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hDint : Integrable (fun X : Point3 => A*C2*ker X) volume :=
    hkerInt.const_mul (A*C2)
  refine ⟨K,hK,?_⟩
  intro Q m b c H J p α β hQ hQc hQic hm hb hc hH hJ hp hα hβ
  let Y := angularMeanPath m b c β
  let Yd := angularMeanVelocity b c β
  let Ydd := angularMeanAcceleration b c β
  let V := angularTestPath H J α
  let Vd := angularTestVelocity H J α
  let Vdd := angularTestAcceleration H J α
  have hcaps := anglePaths_caps hB hm hb hc hH hJ hα hβ
  obtain ⟨hYcap,hYdcap,hYddcap,hHcap,hHdcap,hHddcap⟩ := hcaps
  have hB3 : 1 ≤ B3 := by dsimp [B3]; linarith
  have hQ3 : MatCap B3 Q := by intro i j; exact (hQc i j).trans (by dsimp [B3]; linarith)
  have hQi3 : MatCap B3 Q⁻¹ := by intro i j; exact (hQic i j).trans (by dsimp [B3]; linarith)
  have hp3 : ObsCap B3 p := by
    refine ⟨hp.1,?_⟩
    intro X j
    have hR : 0 ≤ 1+r2 X := by linarith [r2_nonneg X]
    have hmul := mul_le_mul_of_nonneg_right (by dsimp [B3]; linarith : B ≤ B3) hR
    exact (hp.2 X j).trans (by nlinarith)
  have hYpath : ∀ t, TriGauss.HasPointDerivAt Y (Yd t) t := by
    intro t; exact angleMean_hasPointDeriv m b c β t
  have hYdpath : ∀ t, TriGauss.HasPointDerivAt Yd (Ydd t) t := by
    intro t; exact angleMeanVelocity_hasPointDeriv b c β t
  have hHpath : ∀ t, TriGauss.HasPointDerivAt V (Vd t) t := by
    intro t; exact angleTest_hasPointDeriv H J α t
  have hHdpath : ∀ t, TriGauss.HasPointDerivAt Vd (Vdd t) t := by
    intro t; exact angleTestVelocity_hasPointDeriv H J α t
  have hf : ∀ t, HasDerivAt (angularProbe Q m b c H J p α β)
      (angularSlope Q m b c H J p α β t) t := by
    intro t
    exact angularProbe_hasDerivAt B hB Q m b c H J p α β t
      hQ hQc hQic hm hb hc hH hJ hp hα hβ
  have hg : ∀ t, HasDerivAt (angularSlope Q m b c H J p α β)
      (∫ X, probePathIntegrandSecond Q Y Yd Ydd V Vd Vdd p t X) t := by
    intro t
    have hRaw := probePath_slope_integral_hasDerivAt B3 hB3 Q Y Yd Ydd V Vd Vdd p t
      hQ hQ3 hQi3 hYcap hYdcap hYddcap hHcap hHdcap hHddcap hp3
      hYpath hYdpath hHpath hHdpath
    have hEq := angularSlope_eq_integral B hB Q m b c H J p α β t
      hQ hQc hQic hm hb hc hH hJ hp hα hβ
    have hfun : (fun s => angularSlope Q m b c H J p α β s) =
        (fun s => ∫ X, probePathIntegrandSlope Q Y Yd V Vd p s X) := by
      funext s
      exact angularSlope_eq_integral B hB Q m b c H J p α β s
        hQ hQc hQic hm hb hc hH hJ hp hα hβ
    have hRaw' := hRaw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (congrFun hfun))
    exact hRaw'
  have hbound : ∀ t, |(∫ X, probePathIntegrandSecond Q Y Yd Ydd V Vd Vdd p t X)| ≤ K := by
    intro t
    have hnormal' (s : ℝ) (X : Point3) :
        |TriGauss.normal Q (Y s) X| ≤ A*Real.exp (-a*r2 X) :=
      hnormal Q (Y s) hQ hQ3 hQi3 (hYcap s) X
    have hpoint : ∀ X, |probePathIntegrandSecond Q Y Yd Ydd V Vd Vdd p t X| ≤
        A*C2*ker X := by
      intro X
      have hh := probePathIntegrandSecond_uniform_bound hB3 hA Q Y Yd Ydd V Vd Vdd p X t
        hQi3 hYcap hYdcap hYddcap hHcap hHdcap hHddcap (hp3.2)
        (fun s => hnormal' s X)
      simpa [C2,ker, mul_assoc] using hh
    have hpcont : Continuous p := continuous_pi_iff.mpr hp3.1
    have hsecondCont : Continuous (fun X : Point3 =>
        probePathIntegrandSecond Q Y Yd Ydd V Vd Vdd p t X) := by
      have hn : Continuous (fun X : Point3 => TriGauss.normal Q (Y t) X) :=
        (TriGauss.normal_smooth Q (Y t)).continuous
      change Continuous (fun X => TriGauss.normal Q (Y t) X *
        ((TriGauss.scoreQuadratic Q (Y t) (Yd t) 0 X ^ 2 +
          (dot3 (-(Q⁻¹ *ᵥ Yd t)) (Yd t) + dot3 (TriGauss.score Q (Y t) X) (Ydd t)))*
          dot3 (V t) (p X) + 2*TriGauss.scoreQuadratic Q (Y t) (Yd t) 0 X *
          dot3 (Vd t) (p X) + dot3 (Vdd t) (p X)))
      fun_prop [TriGauss.scoreQuadratic, TriGauss.score, dot3, vdot]
    have hsecondInt : Integrable
        (fun X => probePathIntegrandSecond Q Y Yd Ydd V Vd Vdd p t X) volume := by
      apply integrable_of_polynomial_gaussian_bound3 _ 3 a (A*C2) ha (by positivity)
        hsecondCont.aestronglyMeasurable
      intro X
      simpa [Real.norm_eq_abs, ker, mul_assoc] using hpoint X
    have habs : |∫ X, probePathIntegrandSecond Q Y Yd Ydd V Vd Vdd p t X| ≤
        ∫ X, |probePathIntegrandSecond Q Y Yd Ydd V Vd Vdd p t X| :=
      abs_integral_le_integral_abs
    have hmono := integral_mono_ae hsecondInt.norm hDint
      (ae_of_all _ fun X => hpoint X)
    calc
      |∫ X, probePathIntegrandSecond Q Y Yd Ydd V Vd Vdd p t X| ≤
          ∫ X, |probePathIntegrandSecond Q Y Yd Ydd V Vd Vdd p t X| := habs
      _ ≤ ∫ X, A*C2*ker X := hmono
      _ = K := by simp [K, ← integral_const_mul, mul_assoc]
  exact remainder_of_hasDerivAt_bound hK hf hg hbound

end TriEntropy
end
end Landau.Sharp
