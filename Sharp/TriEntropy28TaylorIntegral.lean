module
public import Sharp.TriEntropy28TaylorProbe
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace TriEntropy
open TriBayes TriGauss AngleMix

theorem probePath_integral_hasDerivAt (B : ℝ) (hB : 1 ≤ B)
    (Q : TriGauss.Mat) (Y Ydot H Hdot : ℝ → Point3)
    (p : Point3 → Point3) (θ : ℝ) (hQ : Q.PosDef)
    (hQc : MatCap B Q) (hQic : MatCap B Q⁻¹)
    (hYcap : ∀ t, VecCap B (Y t)) (hYdcap : ∀ t, VecCap B (Ydot t))
    (hHcap : ∀ t, VecCap B (H t)) (hHdcap : ∀ t, VecCap B (Hdot t))
    (hp : ObsCap B p)
    (hY : ∀ t, TriGauss.HasPointDerivAt Y (Ydot t) t)
    (hH : ∀ t, TriGauss.HasPointDerivAt H (Hdot t) t) :
    HasDerivAt (fun t => ∫ X, probePathIntegrand Q Y H p t X)
      (∫ X, probePathIntegrandSlope Q Y Ydot H Hdot p θ X) θ := by
  obtain ⟨A,a,hA,ha,hnormal⟩ := normal_uniform (B:=B) hB
  let CS : ℝ := 9*B^2*(B+1)
  let CP : ℝ := 3*B^2
  let CD : ℝ := CS*CP+CP
  let baseBound : Point3 → ℝ := fun X => (A*CP)*(1+r2 X)^2*Real.exp (-a*r2 X)
  let derivBound : Point3 → ℝ := fun X => (A*CD)*(1+r2 X)^2*Real.exp (-a*r2 X)
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hCD : 0 ≤ CD := by dsimp [CD,CS,CP]; positivity
  have hR (X : Point3) : 1 ≤ 1+r2 X := by
    have hx := r2_nonneg X
    linarith
  have hnormal' (t : ℝ) (X : Point3) :
      |TriGauss.normal Q (Y t) X| ≤ A*Real.exp (-a*r2 X) :=
    hnormal Q (Y t) hQ hQc hQic (hYcap t) X
  have hpcont : Continuous p := continuous_pi_iff.mpr hp.1
  have hbaseMeas : ∀ t, AEStronglyMeasurable
      (fun X => probePathIntegrand Q Y H p t X) volume := by
    intro t
    change AEStronglyMeasurable
      (fun X => TriGauss.normal Q (Y t) X * dot3 (H t) (p X)) volume
    have hn : Continuous (fun X : Point3 => TriGauss.normal Q (Y t) X) :=
      (TriGauss.normal_smooth Q (Y t)).continuous
    have hd : Continuous (fun X : Point3 => dot3 (H t) (p X)) := by
      fun_prop [dot3]
    exact (hn.mul hd).aestronglyMeasurable
  have hderivMeas : AEStronglyMeasurable
      (fun X => probePathIntegrandSlope Q Y Ydot H Hdot p θ X) volume := by
    change AEStronglyMeasurable
      (fun X => TriGauss.normal Q (Y θ) X *
        (TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X * dot3 (H θ) (p X) +
          dot3 (Hdot θ) (p X))) volume
    have hn : Continuous (fun X : Point3 => TriGauss.normal Q (Y θ) X) :=
      (TriGauss.normal_smooth Q (Y θ)).continuous
    have hc : Continuous (fun X : Point3 =>
        TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X) := by
      fun_prop [TriGauss.scoreQuadratic, TriGauss.score, dot3, vdot]
    have hd : Continuous (fun X : Point3 => dot3 (H θ) (p X)) := by
      fun_prop [dot3]
    have he : Continuous (fun X : Point3 => dot3 (Hdot θ) (p X)) := by
      fun_prop [dot3]
    exact (hn.mul ((hc.mul hd).add he)).aestronglyMeasurable
  have hbaseInt : Integrable (fun X => probePathIntegrand Q Y H p θ X) volume := by
    have hbound : ∀ X, ‖probePathIntegrand Q Y H p θ X‖ ≤
        (A*CP)*(1+r2 X)^1*Real.exp (-a*r2 X) := by
      intro X
      rw [Real.norm_eq_abs,probePathIntegrand,abs_mul]
      have hd := dot3_growth_bound hB (H θ) (hHcap θ) p X (hp.2 X)
      calc
        |TriGauss.normal Q (Y θ) X| * |dot3 (H θ) (p X)| ≤
            (A*Real.exp (-a*r2 X))*(CP*(1+r2 X)) :=
          mul_le_mul (hnormal' θ X) (by simpa [CP] using hd)
            (abs_nonneg _) (by positivity)
        _ = (A*CP)*(1+r2 X)^1*Real.exp (-a*r2 X) := by ring
    apply integrable_of_polynomial_gaussian_bound3 _ 1 a (A*CP) ha (by positivity)
      (hbaseMeas θ)
    exact hbound
  have hderivBoundInt : Integrable derivBound volume := by
    have hcont : Continuous derivBound := by
      dsimp [derivBound]
      fun_prop
    apply integrable_of_polynomial_gaussian_bound3 _ 2 a (A*CD) ha (by positivity)
      hcont.aestronglyMeasurable
    intro X
    simp [derivBound, abs_of_nonneg hA, abs_of_nonneg hCD]
  have hderivDom : ∀ X, ∀ t, |probePathIntegrandSlope Q Y Ydot H Hdot p t X| ≤
      derivBound X := by
    intro X t
    let R := 1+r2 X
    have hscore : |TriGauss.scoreQuadratic Q (Y t) (Ydot t) 0 X| ≤ CS*R := by
      have hs := score_coordinate_uniform_bound hB Q (Y t) X hQic (hYcap t)
      have hv := dot3_one_side_growth_bound (C:=3*B*(B+1)) hB R
        (Ydot t) (fun j => TriGauss.score Q (Y t) X j) (hYdcap t) (by
          intro j
          simpa [R] using hs j)
      have hcomm : dot3 (Ydot t) (TriGauss.score Q (Y t) X) =
          dot3 (TriGauss.score Q (Y t) X) (Ydot t) := by
        unfold dot3
        exact dotProduct_comm _ _
      rw [hcomm] at hv
      have hq : TriGauss.scoreQuadratic Q (Y t) (Ydot t) 0 X =
          dot3 (TriGauss.score Q (Y t) X) (Ydot t) := by
        simp [TriGauss.scoreQuadratic,vdot,dot3,Matrix.trace]
      rw [hq]
      calc
        |dot3 (TriGauss.score Q (Y t) X) (Ydot t)| ≤
            3*B*(3*B*(B+1))*R := hv
        _ = CS*R := by dsimp [CS]; ring
    have hA0 : |dot3 (H t) (p X)| ≤ CP*R := by
      simpa [CP,R] using dot3_growth_bound hB (H t) (hHcap t) p X (hp.2 X)
    have hB0 : |dot3 (Hdot t) (p X)| ≤ CP*R := by
      simpa [CP,R] using dot3_growth_bound hB (Hdot t) (hHdcap t) p X (hp.2 X)
    have hCPR : 0 ≤ CP*R := mul_nonneg hCP (by
      dsimp [R]
      linarith [r2_nonneg X])
    have hCSR : 0 ≤ CS*R := by
      apply mul_nonneg
      · dsimp [CS]
        positivity
      · dsimp [R]
        linarith [r2_nonneg X]
    rw [probePathIntegrandSlope,abs_mul]
    have hsum :
        |TriGauss.scoreQuadratic Q (Y t) (Ydot t) 0 X * dot3 (H t) (p X) +
          dot3 (Hdot t) (p X)| ≤ CD*R^2 := by
      calc
        _ ≤ |TriGauss.scoreQuadratic Q (Y t) (Ydot t) 0 X| *
              |dot3 (H t) (p X)| + |dot3 (Hdot t) (p X)| := by
          simpa only [abs_mul] using (abs_add_le
            (TriGauss.scoreQuadratic Q (Y t) (Ydot t) 0 X * dot3 (H t) (p X))
            (dot3 (Hdot t) (p X)))
        _ ≤ CS*R*(CP*R)+CP*R := by
          apply add_le_add
          · exact mul_le_mul hscore hA0 (abs_nonneg _) hCSR
          · exact hB0
        _ ≤ CD*R^2 := by
          have hR2 : R ≤ R^2 := by nlinarith [hR X]
          have hl : CP*R ≤ CP*R^2 := mul_le_mul_of_nonneg_left hR2 (by positivity)
          dsimp [CD]
          nlinarith [hl]
    calc
      |TriGauss.normal Q (Y t) X| *
          |TriGauss.scoreQuadratic Q (Y t) (Ydot t) 0 X * dot3 (H t) (p X) +
            dot3 (Hdot t) (p X)| ≤
          (A*Real.exp (-a*r2 X))*(CD*R^2) :=
        mul_le_mul (hnormal' t X) hsum (abs_nonneg _) (by positivity)
      _ = derivBound X := by simp [derivBound,CD,R]; ring
  have hPointwise : ∀ X, ∀ t, HasDerivAt
      (fun t => probePathIntegrand Q Y H p t X)
      (probePathIntegrandSlope Q Y Ydot H Hdot p t X) t := by
    intro X t
    exact probePathIntegrand_hasDerivAt Q Y Ydot H Hdot p t X hQ
      (hY t) (hH t)
  have hRaw := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Metric.ball θ 1) (x₀:=θ) (Metric.ball_mem_nhds θ zero_lt_one)
    (Filter.Eventually.of_forall fun t => hbaseMeas t) hbaseInt hderivMeas
    (ae_of_all _ fun X t ht => hderivDom X t)
    hderivBoundInt
    (ae_of_all _ fun X t ht => hPointwise X t)
  exact hRaw.2.congr_deriv rfl

end TriEntropy
end
end Landau.Sharp
