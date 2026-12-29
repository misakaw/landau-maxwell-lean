module
public import Sharp.Trace29TailLaw
public import Sharp.PathDensity
public import Sharp.PathMeasurable
public import Sharp.PathSpectrum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem pathLaw_one_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} (hq : 0 < q)
    {B : Fin q → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (c : ℝ≥0) (z : Space q) :
    ∃ a : ℝ, 0 < a ∧ Integrable
      (fun y : Space q × ℝ => Real.exp (a*(r2 y.1 + |y.2|))) (pathLaw P B c z) := by
  obtain ⟨ae, hae, hE⟩ := rawEnergy_sum_one_exp hB z hq
  obtain ⟨ar, har, hR⟩ := endSquare_sum_one_exp hB hq
  obtain ⟨C,hC,hN0⟩ := gaussian_square_exp_integrable
  let a : ℝ := min (ae/4) (min (ar/4) (C/4))
  have ha : 0 < a := by dsimp [a]; positivity
  have h2E : 2*a ≤ ae := by dsimp [a]; linarith [min_le_left (ae/4) (min (ar/4) (C/4))]
  have h2R : 2*a ≤ ar := by
    dsimp [a]
    have h := min_le_left (ar/4) (C/4)
    linarith [min_le_right (ae/4) (min (ar/4) (C/4)), h]
  have hNcoef : a/2 ≤ C := by
    dsimp [a]
    have h := min_le_right (ar/4) (C/4)
    have h' := min_le_right (ae/4) (min (ar/4) (C/4))
    linarith
  let E : Ω → ℝ := fun ω => ∑ i : Fin q, rawEnergy (B i) (z i) ω
  let R : Ω → ℝ := fun ω => ∑ i : Fin q, (realEnd (B i) ω)^2
  have hEpos (ω : Ω) : 0 ≤ E ω := by
    dsimp [E]
    apply Finset.sum_nonneg
    intro i hi
    unfold rawEnergy
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hRpos (ω : Ω) : 0 ≤ R ω := by
    dsimp [R]
    apply Finset.sum_nonneg
    intro i hi
    positivity
  have hEmeas : AEMeasurable E P := by
    have hv : AEMeasurable (fun ω => fun i : Fin q => rawEnergy (B i) (z i) ω) P :=
      .of_eval (fun i => rawEnergy_meas (hB i) (z i))
    have hs : Measurable (fun v : Fin q → ℝ => ∑ i : Fin q, v i) := by fun_prop
    exact hs.comp_aemeasurable hv
  have hRmeas : AEMeasurable R P := by
    have hv : AEMeasurable (fun ω => fun i : Fin q => (realEnd (B i) ω)^2) P :=
      .of_eval (fun i => (realEnd_meas (hB i)).pow_const 2)
    have hs : Measurable (fun v : Fin q → ℝ => ∑ i : Fin q, v i) := by fun_prop
    exact hs.comp_aemeasurable hv
  have hE2 : Integrable (fun ω => Real.exp (2*a*E ω)) P := by
    apply hE.mono' (Real.measurable_exp.comp_aemeasurable (hEmeas.const_mul (2*a))).aestronglyMeasurable
    filter_upwards with ω
    change |Real.exp (2*a*E ω)| ≤ _
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right h2E (hEpos ω)
  have hR2 : Integrable (fun ω => Real.exp (2*a*R ω)) P := by
    apply hR.mono' (Real.measurable_exp.comp_aemeasurable (hRmeas.const_mul (2*a))).aestronglyMeasurable
    filter_upwards with ω
    change |Real.exp (2*a*R ω)| ≤ _
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right h2R (hRpos ω)
  have hEml : MemLp (fun ω => Real.exp (a*E ω)) 2 P := by
    apply (memLp_two_iff_integrable_sq
      (Real.measurable_exp.comp_aemeasurable (hEmeas.const_mul a)).aestronglyMeasurable).mpr
    convert hE2 using 1
    ext ω
    rw [pow_two]
    change Real.exp (a*E ω) * Real.exp (a*E ω) = Real.exp (2*a*E ω)
    rw [← Real.exp_add]
    congr 1
    ring
  have hRml : MemLp (fun ω => Real.exp (a*R ω)) 2 P := by
    apply (memLp_two_iff_integrable_sq
      (Real.measurable_exp.comp_aemeasurable (hRmeas.const_mul a)).aestronglyMeasurable).mpr
    convert hR2 using 1
    ext ω
    rw [pow_two]
    change Real.exp (a*R ω) * Real.exp (a*R ω) = Real.exp (2*a*R ω)
    rw [← Real.exp_add]
    congr 1
    ring
  have hP : Integrable (fun ω => Real.exp (a*(R ω+E ω))) P := by
    have hp := hRml.integrable_mul hEml
    convert hp using 1
    ext ω
    change Real.exp (a*(R ω+E ω)) = Real.exp (a*R ω) * Real.exp (a*E ω)
    rw [← Real.exp_add]
    congr 1
    ring
  have hN : Integrable (fun x : ℝ => Real.exp ((a/4)*x^2)) (gaussianReal 0 1) := by
    apply hN0.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hcoef : a/4 ≤ C := by linarith [hNcoef]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)
  have hbase : Integrable (fun p : Ω × ℝ =>
      Real.exp (a*(R p.1+E p.1)) * Real.exp ((a/4)*p.2^2))
      (P.prod (gaussianReal 0 1)) := hP.mul_prod hN
  have hrawsig : AEMeasurable (rawSignal B c z) (P.prod (gaussianReal 0 1)) :=
    (pathSignal_meas hB c z).congr (pathSignal_ae hB c z)
  have hrawMap : AEMeasurable
      (fun p : Ω × ℝ => (rawEndpoint B p, rawSignal B c z p))
      (P.prod (gaussianReal 0 1)) := (rawEndpoint_meas hB).prodMk hrawsig
  have hYoung (p : Ω × ℝ) :
      r2 (rawEndpoint B p) + |rawSignal B c z p| ≤
        (c:ℝ) + R p.1 + E p.1 + p.2^2/4 := by
    have hsum : ∑ i : Fin q, rawEnergy (B i) (z i) p.1 = E p.1 := rfl
    have hsq : 0 ≤ (c:ℝ)+E p.1 := add_nonneg (NNReal.coe_nonneg _) (hEpos p.1)
    have hsqrt : Real.sqrt ((c:ℝ)+E p.1)^2 = (c:ℝ)+E p.1 := Real.sq_sqrt hsq
    have hYoung' := sq_nonneg (Real.sqrt ((c:ℝ)+E p.1) - |p.2|/2)
    have hsignal : |rawSignal B c z p| = Real.sqrt ((c:ℝ)+E p.1)*|p.2| := by
      unfold rawSignal
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hsignal]
    simp [r2, rawEndpoint, R, E]
    nlinarith [hsqrt, sq_abs p.2, hYoung']
  have hbound : ∀ p : Ω × ℝ,
      Real.exp (a*(r2 (rawEndpoint B p)+|rawSignal B c z p|)) ≤
        Real.exp (a*(c:ℝ)) *
          (Real.exp (a*(R p.1+E p.1))*Real.exp ((a/4)*p.2^2)) := by
    intro p
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (hYoung p) ha.le
    nlinarith
  have hRawTarget : Integrable
      (fun p : Ω × ℝ => Real.exp (a*(r2 (rawEndpoint B p)+|rawSignal B c z p|)))
      (P.prod (gaussianReal 0 1)) := by
    have hmajor := hbase.const_mul (Real.exp (a*(c:ℝ)))
    have htest : Measurable (fun y : Space q × ℝ => Real.exp (a*(r2 y.1+|y.2|))) := by
      unfold r2
      fun_prop
    apply hmajor.mono' (htest.comp_aemeasurable hrawMap).aestronglyMeasurable
    filter_upwards with p
    change |Real.exp (a*(r2 (rawEndpoint B p)+|rawSignal B c z p|))| ≤ _
    rw [abs_of_pos (Real.exp_pos _)]
    exact hbound p
  have hEq : (fun p : Ω × ℝ =>
      Real.exp (a*(r2 (rawEndpoint B p)+|pathSignal B c z p|))) =ᵐ[P.prod (gaussianReal 0 1)]
      (fun p => Real.exp (a*(r2 (rawEndpoint B p)+|rawSignal B c z p|))) := by
    filter_upwards [pathSignal_ae hB c z] with p hp
    simp [hp]
  have hTarget : Integrable
      (fun p : Ω × ℝ => Real.exp (a*(r2 (rawEndpoint B p)+|pathSignal B c z p|)))
      (P.prod (gaussianReal 0 1)) := hRawTarget.congr hEq.symm
  have hmap : AEMeasurable (fun p : Ω × ℝ => (rawEndpoint B p, pathSignal B c z p))
      (P.prod (gaussianReal 0 1)) :=
    (rawEndpoint_meas hB).prodMk (pathSignal_meas hB c z)
  have htest : Measurable (fun y : Space q × ℝ => Real.exp (a*(r2 y.1+|y.2|))) := by
    unfold r2
    fun_prop
  have hpush := (integrable_map_measure htest.aestronglyMeasurable hmap).mpr hTarget
  refine ⟨a, ha, ?_⟩
  change Integrable (fun y : Space q × ℝ => Real.exp (a*(r2 y.1+|y.2|)))
    (Measure.map (fun p : Ω × ℝ => (rawEndpoint B p, pathSignal B c z p))
      (P.prod (gaussianReal 0 1)))
  exact hpush

end
end Landau.Sharp
