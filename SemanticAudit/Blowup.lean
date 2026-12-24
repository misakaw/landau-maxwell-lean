module

public import SemanticAudit.Source
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section

namespace Article

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A compactly supported continuous kernel of total mass one recovers a locally integrable
function at almost every point under positive spatial blow-up. -/
theorem local_average_limit {d : ℕ} {u : V d → ℝ}
    (hu : LocallyIntegrable u volume)
    (φ : V d → ℝ) (hφ : Continuous φ) (hk : HasCompactSupport φ)
    (h1 : (∫ y, φ y) = 1) :
    ∀ᵐ x ∂volume,
      Tendsto (fun r : ℝ => ∫ y, u (x + r • y) * φ y)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 (u x)) := by
  obtain ⟨R, hRpos, hRbound⟩ := hk.isBounded.exists_pos_norm_le
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hk
  let n : ℕ := Module.finrank ℝ (V d)
  let K : ℝ := M * R ^ n * (volume.real (ball (0 : V d) 1))
  let kernel (x : V d) (r : ℝ) (z : V d) : ℝ :=
    (r ^ n)⁻¹ * φ ((r⁻¹) • (z - x))
  filter_upwards
    [(Besicovitch.vitaliFamily (volume : Measure (V d))).ae_tendsto_average_norm_sub hu]
    with x hx
  have hrad : Tendsto (fun r : ℝ => R * r) (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhdsWithin (0 : ℝ) (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hid : Tendsto id (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (0 : ℝ)) :=
        tendsto_id'.2 nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul hid)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hRpos (by simpa using hr)
  have havg : Tendsto (fun r : ℝ => ⨍ z in closedBall x (R * r), ‖u z - u x‖)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) :=
    (hx.comp (Besicovitch.tendsto_filterAt (volume : Measure (V d)) x)).comp hrad
  have hvolpos : 0 < volume.real (ball (0 : V d) 1) := by
    have h := measure_ball_pos (volume : Measure (V d)) (0 : V d) (by norm_num : (0 : ℝ) < 1)
    simpa only [measureReal_def] using ENNReal.toReal_pos h.ne' measure_ball_lt_top.ne
  have hkernel_integral :
      ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), (∫ z, kernel x r z) = 1 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := by simpa using hr
    have htranslate :
        (∫ z, φ (r⁻¹ • z)) = ∫ z, φ (r⁻¹ • (z - x)) := by
      let f : V d → ℝ := fun z => φ (r⁻¹ • (z - x))
      have heq : (fun z : V d => f (x + z)) = fun z => φ (r⁻¹ • z) := by
        funext z
        simp [f]
      rw [← heq, integral_add_left_eq_self f x]
    have hscale := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (μ := volume) φ r⁻¹ (hR := by positivity)
    calc
      (∫ z, kernel x r z)
          = (r ^ n)⁻¹ * ∫ z, φ (r⁻¹ • (z - x)) := by
              simp [kernel, integral_const_mul]
      _ = (r ^ n)⁻¹ * ∫ z, φ (r⁻¹ • z) := by rw [← htranslate]
      _ = (r ^ n)⁻¹ * (r ^ n * ∫ z, φ z) := by
            rw [hscale]
            simp [n, inv_pow, inv_inv]
      _ = 1 := by rw [h1]; field_simp [pow_ne_zero _ hr.ne']
  have hkernel_support :
      ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0),
        Function.support (kernel x r) ⊆ closedBall x (R * r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr z hz
    have hr : 0 < r := by simpa using hr
    have hφne : φ ((r⁻¹) • (z - x)) ≠ 0 := by
      intro hzero
      apply hz
      simp [kernel, hzero]
    have hy : (r⁻¹) • (z - x) ∈ tsupport φ :=
      subset_tsupport φ (Function.mem_support.mpr hφne)
    have hdist : dist z x ≤ R * r := by
      rw [dist_eq_norm_sub]
      calc
        ‖z - x‖ = ‖r • ((r⁻¹) • (z - x))‖ := by
          congr 1
          simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        _ = r * ‖(r⁻¹) • (z - x)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        _ ≤ r * R := mul_le_mul_of_nonneg_left (hRbound _ hy) hr.le
        _ = R * r := mul_comm _ _
    exact hdist
  have hkernel_bound :
      ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0),
        ∀ z, |kernel x r z| ≤ K / (volume.real (closedBall x (R * r))) := by
    filter_upwards [self_mem_nhdsWithin] with r hr z
    have hr : 0 < r := by simpa using hr
    have hball := Measure.addHaar_real_closedBall (volume : Measure (V d)) x
      (mul_nonneg hRpos.le hr.le)
    have hball_pos : 0 < volume.real (closedBall x (R * r)) := by
      rw [hball]
      positivity
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (φ 0)) (hM 0)
    have hφbound : |φ ((r⁻¹) • (z - x))| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM ((r⁻¹) • (z - x))
    have hcoef : |(r ^ n)⁻¹| = (r ^ n)⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr (pow_pos hr _))]
    have halg :
        (r ^ n)⁻¹ * M = K / (volume.real (closedBall x (R * r))) := by
      rw [hball]
      dsimp [K]
      field_simp [ne_of_gt (pow_pos hRpos _), ne_of_gt hvolpos, ne_of_gt (pow_pos hr _)]
      simp only [n]
      ring
    calc
      |kernel x r z| = (r ^ n)⁻¹ * |φ ((r⁻¹) • (z - x))| := by
        simp [kernel, hcoef]
      _ ≤ (r ^ n)⁻¹ * M := mul_le_mul_of_nonneg_left hφbound (inv_nonneg.mpr (pow_nonneg hr.le _))
      _ = K / (volume.real (closedBall x (R * r))) := halg
  have hu_ball : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0),
      IntegrableOn u (closedBall x (R * r)) volume := by
    filter_upwards with r
    exact hu.integrableOn_isCompact (isCompact_closedBall x (R * r))
  have hlim := tendsto_integral_smul_of_tendsto_average_norm_sub
    (f := u) (c := u x) (g := kernel x) K havg hu_ball
    (tendsto_const_nhds.congr' (by filter_upwards [hkernel_integral] with r hr using hr.symm))
    hkernel_support
    hkernel_bound
  have hchange :
      ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0),
        (∫ y, u (x + r • y) * φ y) = ∫ z, kernel x r z * u z := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := by simpa using hr
    let q : V d → ℝ := fun z => φ (r⁻¹ • z) * u (x + z)
    let f : V d → ℝ := fun z => φ (r⁻¹ • (z - x)) * u z
    calc
      (∫ y, u (x + r • y) * φ y)
          = ∫ y, q (r • y) := by
              congr 1
              funext y
              simp [q, smul_smul, hr.ne', mul_comm]
      _ = (r ^ n)⁻¹ * ∫ z, q z := by
            simpa [q, n, smul_eq_mul] using
              (MeasureTheory.Measure.integral_comp_smul_of_nonneg
                (μ := volume) q r (hR := hr.le))
      _ = (r ^ n)⁻¹ * ∫ z, f z := by
            congr 1
            have heq : (fun z : V d => f (x + z)) = q := by
              funext z
              simp [f, q]
            rw [← heq, integral_add_left_eq_self f x]
      _ = ∫ z, kernel x r z * u z := by
            rw [← integral_const_mul]
            congr 1
            ext z
            simp [kernel, f, mul_assoc]
  exact hlim.congr' (by filter_upwards [hchange] with r hr using hr.symm)

end
end Article
