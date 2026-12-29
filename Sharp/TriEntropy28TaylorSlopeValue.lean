module
public import Sharp.TriEntropy28TaylorAngularDerivative
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TriEntropy
open TriBayes TriGauss AngleMix

/-- The angle score is the integral of the pathwise first derivative. -/
theorem angularSlope_eq_integral (B : ℝ) (hB : 1 ≤ B)
    (Q : TriGauss.Mat) (m b c H J : Point3) (p : Point3 → Point3)
    (α β θ : ℝ) (hQ : Q.PosDef) (hQc : MatCap B Q) (hQic : MatCap B Q⁻¹)
    (hm : VecCap B m) (hb : VecCap B b) (hc : VecCap B c)
    (hH : VecCap B H) (hJ : VecCap B J) (hp : ObsCap B p)
    (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1) :
    angularSlope Q m b c H J p α β θ =
      ∫ X, probePathIntegrandSlope Q (angularMeanPath m b c β)
        (angularMeanVelocity b c β) (angularTestPath H J α)
        (angularTestVelocity H J α) p θ X := by
  have hcaps := anglePaths_caps hB hm hb hc hH hJ hα hβ
  obtain ⟨hYcap,hYdcap,_,hHcap,hHdcap,_⟩ := hcaps
  have hB3 : 1 ≤ 3*B := by linarith
  have hQ3 : MatCap (3*B) Q := by
    intro i j; exact (hQc i j).trans (by linarith)
  have hQi3 : MatCap (3*B) Q⁻¹ := by
    intro i j; exact (hQic i j).trans (by linarith)
  have hp3 : ObsCap (3*B) p := by
    refine ⟨hp.1, ?_⟩
    intro X j
    have hR : 0 ≤ 1+r2 X := by linarith [r2_nonneg X]
    have hmul := mul_le_mul_of_nonneg_right (by linarith : B ≤ 3*B) hR
    exact (hp.2 X j).trans (by nlinarith)
  have hY : ∀ t, TriGauss.HasPointDerivAt (angularMeanPath m b c β)
      (angularMeanVelocity b c β t) t := fun t => angleMean_hasPointDeriv m b c β t
  have hHpath : ∀ t, TriGauss.HasPointDerivAt (angularTestPath H J α)
      (angularTestVelocity H J α t) t := fun t => angleTest_hasPointDeriv H J α t
  have hAngular := angularProbe_hasDerivAt B hB Q m b c H J p α β θ
    hQ hQc hQic hm hb hc hH hJ hp hα hβ
  have hRaw := probePath_integral_hasDerivAt (3*B) hB3 Q
    (angularMeanPath m b c β) (angularMeanVelocity b c β)
    (angularTestPath H J α) (angularTestVelocity H J α) p θ hQ hQ3 hQi3
    hYcap hYdcap hHcap hHdcap hp3 hY hHpath
  have hfun : (fun t => ∫ X, probePathIntegrand Q
      (angularMeanPath m b c β) (angularTestPath H J α) p t X) =
      angularProbe Q m b c H J p α β := by
    funext t
    simp [angularProbe, probe, probePathIntegrand, angularMeanPath, angularTestPath]
  have hRaw' := hRaw.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (congrFun hfun))
  exact hAngular.unique hRaw'

end TriEntropy
end
end Landau.Sharp
