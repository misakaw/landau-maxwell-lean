module
public import Sharp.Trace29TailEnergy
public import Sharp.EndpointVariance
public import Sharp.PathMeasurable
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem rawEnergy_le_bridge_endpoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (z : ℝ) :
    ∀ᵐ ω ∂P, rawEnergy B z ω ≤ 2 * pinEnergy (realPin B) z 0 ω +
      (2/3) * (realEnd B ω)^2 := by
  filter_upwards [hB.cont] with ω hpath
  have hcontB : Continuous (fun t : ℝ => B t.toNNReal ω) :=
    hpath.comp continuous_real_toNNReal
  have hcontPin : Continuous (fun t : ℝ => realPin B t ω) := by
    unfold realPin
    exact hcontB.sub ((NNReal.continuous_coe.comp continuous_real_toNNReal).mul
      continuous_const)
  have hcontF : Continuous (fun t : ℝ => (z + Real.sqrt 2 * B t.toNNReal ω)^2) := by
    fun_prop
  have hcontG : Continuous (fun t : ℝ =>
      2 * (z + Real.sqrt 2 * realPin B t ω)^2 +
        2 * (t * realEnd B ω)^2) := by
    fun_prop
  have hcontU : Continuous (fun t : ℝ => z + Real.sqrt 2 * realPin B t ω) := by
    fun_prop
  have hpow : (∫ t in (0:ℝ)..1, t^2) = (1:ℝ)/3 := by
    rw [integral_pow]
    norm_num
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (0:ℝ) ≤ 1)
    (hcontF.intervalIntegrable (μ := volume) 0 1)
    (hcontG.intervalIntegrable (μ := volume) 0 1) (fun t ht => by
      have ht0 : 0 ≤ t := ht.1
      have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0
      have hid : z + Real.sqrt 2 * B t.toNNReal ω =
          (z + Real.sqrt 2 * realPin B t ω) + t * realEnd B ω := by
        rw [realPin, pinned, realEnd, hcoe]
        ring
      rw [hid]
      nlinarith [sq_nonneg ((z + Real.sqrt 2 * realPin B t ω) - t * realEnd B ω)])
  unfold rawEnergy
  calc
    (∫ t in (0:ℝ)..1, (z + Real.sqrt 2 * B t.toNNReal ω)^2) ≤
        ∫ t in (0:ℝ)..1,
          2 * (z + Real.sqrt 2 * realPin B t ω)^2 + 2 * (t * realEnd B ω)^2 := hmain
    _ = 2 * pinEnergy (realPin B) z 0 ω + (2/3) * (realEnd B ω)^2 := by
      have hI1 : IntervalIntegrable
          (fun t : ℝ => 2 * (z + Real.sqrt 2 * realPin B t ω)^2) volume 0 1 :=
        ((hcontU.pow 2).const_mul 2).intervalIntegrable 0 1
      have hI2 : IntervalIntegrable
          (fun t : ℝ => 2 * (t * realEnd B ω)^2) volume 0 1 :=
        ((continuous_id.mul continuous_const).pow 2).const_mul 2 |>.intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hI1 hI2]
      have hfirst : (∫ t in (0:ℝ)..1,
          2 * (z + Real.sqrt 2 * realPin B t ω)^2) =
          2 * pinEnergy (realPin B) z 0 ω := by
        simp [pinEnergy, shiftedPin]
      have hsecond : (∫ t in (0:ℝ)..1,
          2 * (t * realEnd B ω)^2) = (2/3) * (realEnd B ω)^2 := by
        calc
          (∫ t in (0:ℝ)..1, 2 * (t * realEnd B ω)^2) =
              (2 * (realEnd B ω)^2) * (∫ t in (0:ℝ)..1, t^2) := by
                rw [show (fun t : ℝ => 2 * (t * realEnd B ω)^2) =
                  fun t => (2 * (realEnd B ω)^2) * t^2 by funext t; ring,
                  intervalIntegral.integral_const_mul]
          _ = (2/3) * (realEnd B ω)^2 := by rw [hpow]; ring
      rw [hfirst, hsecond]


theorem rawEnergy_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (z : ℝ) :
    AEMeasurable (rawEnergy B z) P := by
  let U := fun ω => bridgeStats B z ω
  let e := fun ω => realEnd B ω
  have hU : AEMeasurable U P := stats_meas hB z
  have he : AEMeasurable e P := realEnd_meas hB
  have hp : AEMeasurable (fun ω => (U ω, e ω)) P := hU.prodMk he
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => evalStats p.2 p.1) := by
    unfold evalStats
    fun_prop
  have hc := hm.comp_aemeasurable hp
  have hEq : (fun ω => evalStats (e ω) (U ω)) =ᵐ[P] rawEnergy B z := by
    filter_upwards [pin_paths hB] with ω hω
    unfold e U
    rw [eval_bridgeStats hω z (realEnd B ω), pin_at_endpoint]
  exact hc.congr hEq

theorem rawEnergy_one_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (z : ℝ) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun ω => Real.exp (a * rawEnergy B z ω)) P := by
  obtain ⟨ab, hab, hbridge⟩ := pin_energy_one_exp hB z
  obtain ⟨C, hC, hG⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 2)
  have hG' : Integrable (fun x : ℝ => Real.exp (C*x^2)) (gaussianReal 0 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using hG
  let a : ℝ := min (ab/4) (C/4)
  have ha : 0 < a := by dsimp [a]; positivity
  have hab4 : 4*a ≤ ab := by dsimp [a]; linarith [min_le_left (ab/4) (C/4)]
  have hC4 : 4*a/3 ≤ C := by dsimp [a]; linarith [min_le_right (ab/4) (C/4)]
  have hendLaw : Measure.map (realEnd B) P = gaussianReal 0 2 := by
    let B' : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ => B
    have h' : IsBrownianReal (B' 0) P := by simpa [B'] using hB
    have h := (realEnd_hasLaw (i := (0 : Fin 1)) (B := B') h').map_eq
    simpa [B'] using h
  have hmEnd : Measurable (fun x : ℝ => Real.exp ((4*a/3)*x^2)) := by fun_prop
  have hEnd : Integrable (fun ω => Real.exp ((4*a/3)*(realEnd B ω)^2)) P := by
    have hsmall : Integrable (fun x : ℝ => Real.exp ((4*a/3)*x^2)) (gaussianReal 0 2) := by
      apply hG'.mono' (by fun_prop)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hC4 (sq_nonneg x)
    have hm := (integrable_map_measure hmEnd.aestronglyMeasurable
      (realEnd_meas hB)).mp
    rw [← hendLaw] at hsmall
    exact hm hsmall
  have hbridge4 : Integrable (fun ω => Real.exp (4*a*pinEnergy (realPin B) z 0 ω)) P := by
    have hEmeas : AEMeasurable (pinEnergy (realPin B) z 0) P :=
      (brownian_energy_bound hB z 0).1.aemeasurable
    have hm : AEMeasurable (fun ω => Real.exp (4*a*pinEnergy (realPin B) z 0 ω)) P :=
      Real.measurable_exp.comp_aemeasurable (hEmeas.const_mul (4*a))
    apply hbridge.mono' hm.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hE : 0 ≤ pinEnergy (realPin B) z 0 ω :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hab4 hE
  have hf2 : MemLp (fun ω => Real.exp (2*a*pinEnergy (realPin B) z 0 ω)) 2 P := by
    have hEmeas : AEMeasurable (pinEnergy (realPin B) z 0) P :=
      (brownian_energy_bound hB z 0).1.aemeasurable
    have hm : AEMeasurable (fun ω => Real.exp (2*a*pinEnergy (realPin B) z 0 ω)) P :=
      Real.measurable_exp.comp_aemeasurable (hEmeas.const_mul (2*a))
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    convert hbridge4 using 1
    ext ω
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hg2 : MemLp (fun ω => Real.exp ((2*a/3)*(realEnd B ω)^2)) 2 P := by
    have hm2 : Measurable (fun x : ℝ => Real.exp ((2*a/3)*x^2)) := by fun_prop
    have hm : AEMeasurable (fun ω => Real.exp ((2*a/3)*(realEnd B ω)^2)) P :=
      hm2.comp_aemeasurable (realEnd_meas hB)
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    convert hEnd using 1
    ext ω
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hprod : Integrable (fun ω =>
      Real.exp (2*a*pinEnergy (realPin B) z 0 ω) *
      Real.exp ((2*a/3)*(realEnd B ω)^2)) P := hf2.integrable_mul hg2
  have hraw : AEMeasurable (fun ω => Real.exp (a*rawEnergy B z ω)) P := by
    exact (Real.measurable_exp.comp_aemeasurable ((rawEnergy_meas hB z).const_mul a))
  have hbound : ∀ᵐ ω ∂P,
      Real.exp (a*rawEnergy B z ω) ≤
        Real.exp (2*a*pinEnergy (realPin B) z 0 ω) *
        Real.exp ((2*a/3)*(realEnd B ω)^2) := by
    filter_upwards [rawEnergy_le_bridge_endpoint hB z] with ω hω
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha0 : 0 ≤ a := ha.le
    nlinarith [hω]
  refine ⟨a, ha, ?_⟩
  apply hprod.mono' hraw.aestronglyMeasurable
  filter_upwards [hbound] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hω


theorem rawEnergy_sum_one_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (z : Space q) (hq : 0 < q) :
    ∃ a : ℝ, 0 < a ∧
      Integrable (fun ω => Real.exp (a * ∑ i, rawEnergy (B i) (z i) ω)) P := by
  classical
  let ai : Fin q → ℝ := fun i => Classical.choose (rawEnergy_one_exp (hB i) (z i))
  have hai : ∀ i, 0 < ai i ∧
      Integrable (fun ω => Real.exp (ai i * rawEnergy (B i) (z i) ω)) P := by
    intro i
    exact Classical.choose_spec (rawEnergy_one_exp (hB i) (z i))
  let A : ℝ := ∑ i : Fin q, 1 / ai i
  let b : ℝ := 1 / (1 + A)
  let a : ℝ := b / (q:ℝ)
  have hA : 0 ≤ A := by
    dsimp [A]
    apply Finset.sum_nonneg
    intro i hi
    exact (one_div_pos.mpr (hai i).1).le
  have hden : 0 < 1 + A := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb_le : ∀ i, b ≤ ai i := by
    intro i
    have hs : 1 / ai i ≤ A := by
      dsimp [A]
      exact Finset.single_le_sum (fun j hj => le_of_lt (one_div_pos.mpr (hai j).1))
        (Finset.mem_univ i)
    have hrec : 1 / ai i ≤ 1 / b := by
      dsimp [b]
      have hs' : 1 / ai i ≤ 1 + A := le_trans hs (by linarith)
      field_simp [ne_of_gt (hai i).1, ne_of_gt hden]
      nlinarith
    by_contra hnot
    have hlt : ai i < b := lt_of_not_ge hnot
    have hrev : 1 / b < 1 / ai i := one_div_lt_one_div_of_lt (hai i).1 hlt
    linarith
  have hEpos (i : Fin q) (ω : Ω) : 0 ≤ rawEnergy (B i) (z i) ω := by
    unfold rawEnergy
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hcoord : ∀ i, Integrable (fun ω => Real.exp (b * rawEnergy (B i) (z i) ω)) P := by
    intro i
    have hm : AEMeasurable (fun ω => Real.exp (b*rawEnergy (B i) (z i) ω)) P := by
      exact Real.measurable_exp.comp_aemeasurable ((rawEnergy_meas (hB i) (z i)).const_mul b)
    apply (hai i).2.mono' hm.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (hb_le i) (hEpos i ω)
  have hJ : ∀ ω, Real.exp (a*(∑ i : Fin q, rawEnergy (B i) (z i) ω)) ≤
      ∑ i : Fin q, (1/(q:ℝ))*Real.exp (b*rawEnergy (B i) (z i) ω) := by
    intro ω
    have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
    have hsumw : (∑ i : Fin q, (1/(q:ℝ))) = 1 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hqR]
    have hj := convexOn_exp.map_sum_le
      (t := Finset.univ) (w := fun _ : Fin q => 1/(q:ℝ))
      (p := fun i => b*rawEnergy (B i) (z i) ω)
      (fun i hi => div_nonneg zero_le_one hqR.le) hsumw (fun i hi => Set.mem_univ _)
    have hleft : (∑ i : Fin q, (1/(q:ℝ))*(b*rawEnergy (B i) (z i) ω)) =
        a*(∑ i : Fin q, rawEnergy (B i) (z i) ω) := by
      calc
        (∑ i : Fin q, (1/(q:ℝ))*(b*rawEnergy (B i) (z i) ω)) =
            ∑ i : Fin q, a*rawEnergy (B i) (z i) ω := by
              apply Finset.sum_congr rfl
              intro i hi
              dsimp [a, b]
              field_simp [ne_of_gt hqR, ne_of_gt hden]
        _ = a*(∑ i : Fin q, rawEnergy (B i) (z i) ω) := by rw [Finset.mul_sum]
    simp only [smul_eq_mul] at hj
    rw [hleft] at hj
    exact hj
  let rhs (ω : Ω) := ∑ i : Fin q, (1/(q:ℝ))*Real.exp (b*rawEnergy (B i) (z i) ω)
  have hRhs : Integrable rhs P := by
    unfold rhs
    apply integrable_finsetSum
    intro i hi
    exact (hcoord i).const_mul (1/(q:ℝ))
  have hsumMeas : AEMeasurable (fun ω => ∑ i : Fin q, rawEnergy (B i) (z i) ω) P := by
    have hv : AEMeasurable (fun ω => fun i : Fin q => rawEnergy (B i) (z i) ω) P :=
      .of_eval (fun i => rawEnergy_meas (hB i) (z i))
    have hs : Measurable (fun v : Fin q → ℝ => ∑ i : Fin q, v i) := by fun_prop
    exact hs.comp_aemeasurable hv
  have hm : AEMeasurable
      (fun ω => Real.exp (a*∑ i : Fin q, rawEnergy (B i) (z i) ω)) P :=
    Real.measurable_exp.comp_aemeasurable (hsumMeas.const_mul a)
  refine ⟨a, ha, ?_⟩
  apply hRhs.mono' hm.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hJ ω

end
end Landau.Sharp
