module

public import Landau.VectorIncrement
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.Process.Basic

@[expose] public section

/-! Vector increments are independent of the complete record history at the left endpoint. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open WithLp
open scoped ENNReal ContDiff NNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {d : ℕ} {s t : ℝ}
variable [NeZero d]

namespace Experiment
variable (E : Experiment d)

def pastPhase (s : ℝ) (J : Finset (PastTag (d := d) s)) (b : J → ℝ)
    (r : Records d) : ℝ := ∑ p : J, b p * r p.1.1

omit [NeZero d] in
theorem pastPhase_cylinder (J : Finset (PastTag (d := d) s)) (b : J → ℝ) :
    Cylinder (pastPhase s J b) := by
  unfold pastPhase
  exact Cylinder.sum _ fun p _ => (Cylinder.const _).mul (Cylinder.coord p.1.1)

omit [NeZero d] in
theorem pastPhase_known (J : Finset (PastTag (d := d) s)) (b : J → ℝ) :
    Known s (pastPhase s J b) := by
  intro x y hxy
  unfold pastPhase
  apply Finset.sum_congr rfl
  intro p hp
  rw [hxy p.1.1 p.1.2]

theorem vectorStep_indep_history_fin (J : Finset (PastTag (d := d) s))
    (hs : 0 ≤ s) (hst : s ≤ t) :
    IndepFun (E.vectorStep s t)
      (fun w (p : J) => E.history s w p.1) E.P := by
  classical
  have hX : AEMeasurable (E.vectorStep s t) E.P :=
    (E.vectorStep_measurable s t).aemeasurable
  have hYmeas : Measurable (fun w (p : J) => E.history s w p.1) := by
    change Measurable (fun w (p : J) => E.obs w p.1.1)
    apply measurable_pi_iff.mpr
    intro p
    exact (measurable_pi_iff.mp E.meas) p.1.1
  have hY : AEMeasurable (fun w (p : J) => E.history s w p.1) E.P := hYmeas.aemeasurable
  rw [indepFun_iff_charFunDual_prod hX hY]
  intro L
  let LX : (Axis d → ℝ) →L[ℝ] ℝ := L.comp (.inl ℝ (Axis d → ℝ) (J → ℝ))
  let LY : (J → ℝ) →L[ℝ] ℝ := L.comp (.inr ℝ (Axis d → ℝ) (J → ℝ))
  let a : Axis d → ℝ := fun i => LX (Pi.single i 1)
  let b : J → ℝ := fun p => LY (Pi.single p 1)
  let A : Records d → ℝ := phaseIncrement a E.brown s t
  let B : Records d → ℝ := fun w => pastPhase s J b (E.obs w)
  let D : Records d → ℝ := fun w => A w + B w
  let Gc : Records d → ℝ := fun r => Real.cos (pastPhase s J b r)
  let Gs : Records d → ℝ := fun r => Real.sin (pastPhase s J b r)
  have hLx (x : Axis d → ℝ) : LX x = ∑ i, a i * x i := by
    have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
      ext j
      classical
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i hi hne
        simp [hne.symm]
      · simp
    calc
      LX x = LX (∑ i, x i • Pi.single i (1 : ℝ)) := by rw [← hx]
      _ = ∑ i, x i * LX (Pi.single i (1 : ℝ)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_smul]
        rfl
      _ = ∑ i, a i * x i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [a, mul_comm]
  have hLy (y : J → ℝ) : LY y = ∑ p, b p * y p := by
    have hy : y = ∑ p, y p • Pi.single p (1 : ℝ) := by
      ext q
      classical
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single q]
      · simp
      · intro p hp hne
        simp [hne.symm]
      · simp
    calc
      LY y = LY (∑ p, y p • Pi.single p (1 : ℝ)) := by rw [← hy]
      _ = ∑ p, y p * LY (Pi.single p (1 : ℝ)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro p hp
        rw [map_smul]
        rfl
      _ = ∑ p, b p * y p := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [b, mul_comm]
  have hLX (w : Records d) : LX (E.vectorStep s t w) = A w := by
    rw [hLx]
    simp [A, phaseIncrement, Experiment.vectorStep]
  have hLY (w : Records d) : LY (fun p : J => E.history s w p.1) = B w := by
    rw [hLy]
    simp [B, history, pastPhase]
  have hL (w : Records d) : L (E.vectorStep s t w, fun p : J => E.history s w p.1) = D w := by
    rw [← L.comp_inl_add_comp_inr]
    rw [hLX, hLY]
  have hAmeas : Measurable A := by
    exact E.phase_meas a s t
  have hBmeas : Measurable B := by
    dsimp [B, pastPhase]
    exact Finset.measurable_sum Finset.univ fun p hp =>
      measurable_const.mul ((measurable_pi_iff.mp E.meas) p.1.1)
  have hDmeas : Measurable D := hAmeas.add hBmeas
  have hGc : Cylinder Gc := (pastPhase_cylinder (s := s) J b).comp Real.continuous_cos
  have hGs : Cylinder Gs := (pastPhase_cylinder (s := s) J b).comp Real.continuous_sin
  have hKc : Known s Gc := (pastPhase_known (s := s) J b).comp Real.cos
  have hKs : Known s Gs := (pastPhase_known (s := s) J b).comp Real.sin
  have hGcB (w : Records d) : Gc (E.obs w) = Real.cos (B w) := by
    rfl
  have hGsB (w : Records d) : Gs (E.obs w) = Real.sin (B w) := by
    rfl
  have hGcInt : (∫ w, Gc (E.obs w) ∂E.P) = ∫ w, Real.cos (B w) ∂E.P := by
    apply integral_congr_ae
    filter_upwards with w
    exact hGcB w
  have hGsInt : (∫ w, Gs (E.obs w) ∂E.P) = ∫ w, Real.sin (B w) ∂E.P := by
    apply integral_congr_ae
    filter_upwards with w
    exact hGsB w
  have hA (w : Records d) : A w = phaseIncrement a E.brown s t w := rfl
  have htrigC : ∫ w, Real.cos (D w) ∂E.P =
      Real.exp (-(t-s)/2 * ∑ i, a i ^ 2) * ∫ w, Real.cos (B w) ∂E.P := by
    have hcc : Integrable (fun w => Real.cos (A w) * Real.cos (B w)) E.P := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hss : Integrable (fun w => Real.sin (A w) * Real.sin (B w)) E.P := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hc := E.joint_char hGc hKc (C := 1)
      (fun _ => by simp [Gc, Real.norm_eq_abs, Real.abs_cos_le_one]) hs hst a
    have hsin := E.joint_char hGs hKs (C := 1)
      (fun _ => by simp [Gs, Real.norm_eq_abs, Real.abs_sin_le_one]) hs hst a
    calc
      ∫ w, Real.cos (D w) ∂E.P =
          ∫ w, (Real.cos (A w) * Real.cos (B w) -
            Real.sin (A w) * Real.sin (B w)) ∂E.P := by
        apply integral_congr_ae
        filter_upwards with w
        simp [D, Real.cos_add]
      _ = (∫ w, Real.cos (A w) * Real.cos (B w) ∂E.P) -
          ∫ w, Real.sin (A w) * Real.sin (B w) ∂E.P := integral_sub hcc hss
      _ = Real.exp (-(t-s)/2 * ∑ i, a i ^ 2) * ∫ w, Real.cos (B w) ∂E.P := by
        have hcc' : (∫ w, Real.cos (A w) * Real.cos (B w) ∂E.P) =
            (∫ w, Gc (E.obs w) * Real.cos (A w) ∂E.P) := by
          apply integral_congr_ae
          filter_upwards with w
          rw [hGcB]
          ring
        have hss' : (∫ w, Real.sin (A w) * Real.sin (B w) ∂E.P) =
            (∫ w, Gs (E.obs w) * Real.sin (A w) ∂E.P) := by
          apply integral_congr_ae
          filter_upwards with w
          rw [hGsB]
          ring
        rw [hcc', hss', hc.1, hsin.2, hGcInt]
        ring
  have htrigS : ∫ w, Real.sin (D w) ∂E.P =
      Real.exp (-(t-s)/2 * ∑ i, a i ^ 2) * ∫ w, Real.sin (B w) ∂E.P := by
    have hsc : Integrable (fun w => Real.sin (A w) * Real.cos (B w)) E.P := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hcs : Integrable (fun w => Real.cos (A w) * Real.sin (B w)) E.P := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hc := E.joint_char hGc hKc (C := 1)
      (fun _ => by simp [Gc, Real.norm_eq_abs, Real.abs_cos_le_one]) hs hst a
    have hsin := E.joint_char hGs hKs (C := 1)
      (fun _ => by simp [Gs, Real.norm_eq_abs, Real.abs_sin_le_one]) hs hst a
    calc
      ∫ w, Real.sin (D w) ∂E.P =
          ∫ w, (Real.sin (A w) * Real.cos (B w) +
            Real.cos (A w) * Real.sin (B w)) ∂E.P := by
        apply integral_congr_ae
        filter_upwards with w
        simp [D, Real.sin_add]
      _ = (∫ w, Real.sin (A w) * Real.cos (B w) ∂E.P) +
          ∫ w, Real.cos (A w) * Real.sin (B w) ∂E.P := integral_add hsc hcs
      _ = Real.exp (-(t-s)/2 * ∑ i, a i ^ 2) * ∫ w, Real.sin (B w) ∂E.P := by
        have hsc' : (∫ w, Real.sin (A w) * Real.cos (B w) ∂E.P) =
            (∫ w, Gc (E.obs w) * Real.sin (A w) ∂E.P) := by
          apply integral_congr_ae
          filter_upwards with w
          rw [hGcB]
          ring
        have hcs' : (∫ w, Real.cos (A w) * Real.sin (B w) ∂E.P) =
            (∫ w, Gs (E.obs w) * Real.cos (A w) ∂E.P) := by
          apply integral_congr_ae
          filter_upwards with w
          rw [hGsB]
          ring
        rw [hsc', hcs', hc.2, hsin.1, hGsInt]
        ring
  have hExpB : Integrable (fun w => Complex.exp (B w * Complex.I)) E.P := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => ?_)
    simp [Complex.norm_exp_ofReal_mul_I]
  have hExpD : Integrable (fun w => Complex.exp (D w * Complex.I)) E.P := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => ?_)
    simp [Complex.norm_exp_ofReal_mul_I]
  have hBRe : (∫ w, Complex.exp (B w * Complex.I) ∂E.P).re =
      ∫ w, Real.cos (B w) ∂E.P := by
    calc
      (∫ w, Complex.exp (B w * Complex.I) ∂E.P).re =
          ∫ w, (Complex.exp (B w * Complex.I)).re ∂E.P := (integral_re hExpB).symm
      _ = ∫ w, Real.cos (B w) ∂E.P := by
        apply integral_congr_ae
        filter_upwards with w
        simp
  have hBIm : (∫ w, Complex.exp (B w * Complex.I) ∂E.P).im =
      ∫ w, Real.sin (B w) ∂E.P := by
    calc
      (∫ w, Complex.exp (B w * Complex.I) ∂E.P).im =
          ∫ w, (Complex.exp (B w * Complex.I)).im ∂E.P := (integral_im hExpB).symm
      _ = ∫ w, Real.sin (B w) ∂E.P := by
        apply integral_congr_ae
        filter_upwards with w
        simp
  have hDRe : (∫ w, Complex.exp (D w * Complex.I) ∂E.P).re =
      ∫ w, Real.cos (D w) ∂E.P := by
    calc
      (∫ w, Complex.exp (D w * Complex.I) ∂E.P).re =
          ∫ w, (Complex.exp (D w * Complex.I)).re ∂E.P := (integral_re hExpD).symm
      _ = ∫ w, Real.cos (D w) ∂E.P := by
        apply integral_congr_ae
        filter_upwards with w
        simp
  have hDIm : (∫ w, Complex.exp (D w * Complex.I) ∂E.P).im =
      ∫ w, Real.sin (D w) ∂E.P := by
    calc
      (∫ w, Complex.exp (D w * Complex.I) ∂E.P).im =
          ∫ w, (Complex.exp (D w * Complex.I)).im ∂E.P := (integral_im hExpD).symm
      _ = ∫ w, Real.sin (D w) ∂E.P := by
        apply integral_congr_ae
        filter_upwards with w
        simp
  have hcomplex : (∫ w, Complex.exp (D w * Complex.I) ∂E.P) =
      (Real.exp (-(t-s)/2 * ∑ i, a i ^ 2) : ℂ) *
        ∫ w, Complex.exp (B w * Complex.I) ∂E.P := by
    apply Complex.ext
    · rw [hDRe]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [hBRe, htrigC]
    · rw [hDIm]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rw [hBIm, htrigS]
  have hcfX : charFunDual (E.P.map (E.vectorStep s t)) LX =
      (Real.exp (-(t-s)/2 * ∑ i, a i ^ 2) : ℂ) := by
    rw [charFunDual_apply]
    rw [integral_map hX (by fun_prop)]
    simp_rw [hLX]
    have hphase := E.phase_char a hs hst 1
    rw [charFun_apply_real] at hphase
    have hmap : E.P.map A = E.P.map (phaseIncrement a E.brown s t) := by rfl
    rw [← hmap] at hphase
    have hAint : (∫ w, Complex.exp (A w * Complex.I) ∂E.P) =
        ∫ z, Complex.exp (z * Complex.I) ∂(E.P.map A) := by
      symm
      exact integral_map hAmeas.aemeasurable (by fun_prop)
    rw [hAint]
    simpa [one_mul] using hphase
  have hcfY : charFunDual (E.P.map (fun w (p : J) => E.history s w p.1)) LY =
      ∫ w, Complex.exp (B w * Complex.I) ∂E.P := by
    rw [charFunDual_apply]
    rw [integral_map hY (by fun_prop)]
    simp_rw [hLY]
  have hXYmeas : Measurable
      (fun w => (E.vectorStep s t w, fun p : J => E.history s w p.1)) := by
    exact (E.vectorStep_measurable s t).prodMk hYmeas
  have hXY : AEMeasurable
      (fun w => (E.vectorStep s t w, fun p : J => E.history s w p.1)) E.P := hXYmeas.aemeasurable
  have hcfXY : charFunDual
      (E.P.map (fun w => (E.vectorStep s t w, fun p : J => E.history s w p.1))) L =
      ∫ w, Complex.exp (D w * Complex.I) ∂E.P := by
    rw [charFunDual_apply]
    rw [integral_map hXY (by fun_prop)]
    simp_rw [hL]
  rw [hcfXY, hcomplex, hcfX, hcfY]

theorem vectorStep_indep_history (hs : 0 ≤ s) (hst : s ≤ t) :
    IndepFun (E.vectorStep s t) (E.history s) E.P := by
  apply IndepFun.indepFun_process₀
    (E.vectorStep_measurable s t).aemeasurable
    (fun p => by
      change AEMeasurable (fun w => E.obs w p.1) E.P
      exact ((measurable_pi_iff.mp E.meas) p.1).aemeasurable)
  intro J
  simpa [history] using E.vectorStep_indep_history_fin J hs hst

end Experiment

end
end Landau.Velocity.Walk
