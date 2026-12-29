module
public import Sharp.TriEntropy28TaylorIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TriEntropy
open TriBayes TriGauss AngleMix

theorem probePath_slope_integral_hasDerivAt (B : ℝ) (hB : 1 ≤ B)
    (Q : TriGauss.Mat) (Y Ydot Yddot H Hdot Hddot : ℝ → Point3)
    (p : Point3 → Point3) (θ : ℝ) (hQ : Q.PosDef)
    (hQc : MatCap B Q) (hQic : MatCap B Q⁻¹)
    (hYcap : ∀ t, VecCap B (Y t)) (hYdcap : ∀ t, VecCap B (Ydot t))
    (hYddcap : ∀ t, VecCap B (Yddot t))
    (hHcap : ∀ t, VecCap B (H t)) (hHdcap : ∀ t, VecCap B (Hdot t))
    (hHddcap : ∀ t, VecCap B (Hddot t)) (hp : ObsCap B p)
    (hY : ∀ t, TriGauss.HasPointDerivAt Y (Ydot t) t)
    (hYd : ∀ t, TriGauss.HasPointDerivAt Ydot (Yddot t) t)
    (hH : ∀ t, TriGauss.HasPointDerivAt H (Hdot t) t)
    (hHd : ∀ t, TriGauss.HasPointDerivAt Hdot (Hddot t) t) :
    HasDerivAt (fun t => ∫ X, probePathIntegrandSlope Q Y Ydot H Hdot p t X)
      (∫ X, probePathIntegrandSecond Q Y Ydot Yddot H Hdot Hddot p θ X) θ := by
  obtain ⟨A,a,hA,ha,hnormal⟩ := normal_uniform (B:=B) hB
  let CS : ℝ := 9*B^2*(B+1)
  let CP : ℝ := 3*B^2
  let CD : ℝ := CS*CP+CP
  let C2 : ℝ := (9*B^2*(B+1))^2*(3*B^2) + 27*B^3*(3*B^2) +
        2*(9*B^2*(B+1))*(3*B^2) + 3*B^2
  let D : Point3 → ℝ := fun X => A*C2*(1+r2 X)^3*Real.exp (-a*r2 X)
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  have hDcont : Continuous D := by dsimp [D]; fun_prop
  have hDint : Integrable D volume := by
    apply integrable_of_polynomial_gaussian_bound3 _ 3 a (A*C2) ha (by positivity)
      hDcont.aestronglyMeasurable
    intro X
    have hR : 0 ≤ 1+r2 X := by linarith [r2_nonneg X]
    simp [D, abs_of_nonneg hA, abs_of_nonneg hC2, abs_of_nonneg hR]
  have hnormal' (t : ℝ) (X : Point3) :
      |TriGauss.normal Q (Y t) X| ≤ A*Real.exp (-a*r2 X) :=
    hnormal Q (Y t) hQ hQc hQic (hYcap t) X
  have hpcont : Continuous p := continuous_pi_iff.mpr hp.1
  have hsecondBound (X : Point3) (t : ℝ) :
      |probePathIntegrandSecond Q Y Ydot Yddot H Hdot Hddot p t X| ≤ D X := by
    have h := probePathIntegrandSecond_uniform_bound hB hA Q Y Ydot Yddot H Hdot Hddot p X t
      hQic hYcap hYdcap hYddcap hHcap hHdcap hHddcap (hp.2)
      (fun s => hnormal' s X)
    simpa [D,C2] using h
  have hbaseMeas : ∀ t, AEStronglyMeasurable
      (fun X => probePathIntegrandSlope Q Y Ydot H Hdot p t X) volume := by
    intro t
    have hn : Continuous (fun X : Point3 => TriGauss.normal Q (Y t) X) :=
      (TriGauss.normal_smooth Q (Y t)).continuous
    have hc : Continuous (fun X : Point3 =>
        TriGauss.scoreQuadratic Q (Y t) (Ydot t) 0 X) := by
      fun_prop [TriGauss.scoreQuadratic, TriGauss.score, dot3, vdot]
    have hd : Continuous (fun X : Point3 => dot3 (H t) (p X)) := by fun_prop [dot3]
    have he : Continuous (fun X : Point3 => dot3 (Hdot t) (p X)) := by fun_prop [dot3]
    exact (hn.mul ((hc.mul hd).add he)).aestronglyMeasurable
  have hbaseInt : Integrable
      (fun X => probePathIntegrandSlope Q Y Ydot H Hdot p θ X) volume := by
    let R : Point3 → ℝ := fun X => 1+r2 X
    let E : Point3 → ℝ := fun X => A*CD*(1+r2 X)^2*Real.exp (-a*r2 X)
    have hEcont : Continuous E := by dsimp [E]; fun_prop
    apply integrable_of_polynomial_gaussian_bound3 _ 2 a (A*CD) ha (by positivity)
      (hbaseMeas θ)
    intro X
    have hscore : |TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X| ≤ CS*R X := by
      have hs := score_coordinate_uniform_bound hB Q (Y θ) X hQic (hYcap θ)
      have hv := dot3_one_side_growth_bound (C:=3*B*(B+1)) hB (R X)
        (Ydot θ) (fun j => TriGauss.score Q (Y θ) X j) (hYdcap θ) (by
          intro j; simpa [R] using hs j)
      have hcomm : dot3 (Ydot θ) (TriGauss.score Q (Y θ) X) =
          dot3 (TriGauss.score Q (Y θ) X) (Ydot θ) := by
        unfold dot3; exact dotProduct_comm _ _
      rw [hcomm] at hv
      have hq : TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X =
          dot3 (TriGauss.score Q (Y θ) X) (Ydot θ) := by
        simp [TriGauss.scoreQuadratic,vdot,dot3,Matrix.trace]
      rw [hq]
      calc
        |dot3 (TriGauss.score Q (Y θ) X) (Ydot θ)| ≤ 3*B*(3*B*(B+1))*R X := hv
        _ = CS*R X := by dsimp [CS]; ring
    have hA0 : |dot3 (H θ) (p X)| ≤ CP*R X := by
      simpa [CP,R] using dot3_growth_bound hB (H θ) (hHcap θ) p X (hp.2 X)
    have hB0 : |dot3 (Hdot θ) (p X)| ≤ CP*R X := by
      simpa [CP,R] using dot3_growth_bound hB (Hdot θ) (hHdcap θ) p X (hp.2 X)
    have hR : 1 ≤ R X := by dsimp [R]; linarith [r2_nonneg X]
    have hCSR : 0 ≤ CS*R X := by
      apply mul_nonneg
      · dsimp [CS]; positivity
      · dsimp [R]; linarith [r2_nonneg X]
    have hsum : |TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X * dot3 (H θ) (p X) +
        dot3 (Hdot θ) (p X)| ≤ CD*(R X)^2 := by
      have h1 : |TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X * dot3 (H θ) (p X) +
          dot3 (Hdot θ) (p X)| ≤ |TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X| *
            |dot3 (H θ) (p X)| + |dot3 (Hdot θ) (p X)| := by
        simpa only [abs_mul] using (abs_add_le
          (TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X * dot3 (H θ) (p X))
          (dot3 (Hdot θ) (p X)))
      calc
        _ ≤ CS*R X*(CP*R X)+CP*R X := by
          apply h1.trans
          apply add_le_add
          · exact mul_le_mul hscore hA0 (abs_nonneg _) hCSR
          · exact hB0
        _ ≤ CD*(R X)^2 := by
          have hR2 : R X ≤ (R X)^2 := by nlinarith
          have hl : CP*R X ≤ CP*(R X)^2 := mul_le_mul_of_nonneg_left hR2 (by positivity)
          dsimp [CD]
          nlinarith [hl]
    have hb : ‖probePathIntegrandSlope Q Y Ydot H Hdot p θ X‖ ≤ E X := by
      rw [Real.norm_eq_abs,probePathIntegrandSlope,abs_mul]
      calc
        _ ≤ (A*Real.exp (-a*r2 X))*(CD*(R X)^2) :=
          mul_le_mul (hnormal' θ X) hsum (abs_nonneg _) (by positivity)
        _ = E X := by simp [E,R]; ring
    simpa [E,R] using hb
  have hpoint : ∀ X t, HasDerivAt
      (fun t => probePathIntegrandSlope Q Y Ydot H Hdot p t X)
      (probePathIntegrandSecond Q Y Ydot Yddot H Hdot Hddot p t X) t := by
    intro X t
    exact probePathIntegrandSlope_hasDerivAt Q Y Ydot Yddot H Hdot Hddot p t X hQ
      (hY t) (hYd t) (hH t) (hHd t)
  have hraw := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Metric.ball θ 1) (x₀:=θ) (Metric.ball_mem_nhds θ zero_lt_one)
    (Filter.Eventually.of_forall fun t => hbaseMeas t) hbaseInt
    (by
      have hn : Continuous (fun X : Point3 =>
          probePathIntegrandSecond Q Y Ydot Yddot H Hdot Hddot p θ X) := by
        have hn0 : Continuous (fun X : Point3 => TriGauss.normal Q (Y θ) X) :=
          (TriGauss.normal_smooth Q (Y θ)).continuous
        change Continuous (fun X => TriGauss.normal Q (Y θ) X *
          ((TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X ^ 2 +
            (dot3 (-(Q⁻¹ *ᵥ Ydot θ)) (Ydot θ) +
              dot3 (TriGauss.score Q (Y θ) X) (Yddot θ))) * dot3 (H θ) (p X) +
            2 * TriGauss.scoreQuadratic Q (Y θ) (Ydot θ) 0 X *
              dot3 (Hdot θ) (p X) + dot3 (Hddot θ) (p X)))
        fun_prop [TriGauss.scoreQuadratic, TriGauss.score, dot3, vdot]
      exact hn.aestronglyMeasurable)
    (ae_of_all _ fun X t ht => hsecondBound X t) hDint
    (ae_of_all _ fun X t ht => hpoint X t)
  exact hraw.2.congr_deriv rfl
end TriEntropy
end
end Landau.Sharp
