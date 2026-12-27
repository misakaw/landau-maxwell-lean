module
public import Sharp.BrownianGain
public import Sharp.ObservationLaw
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

def bridgeLogGain (h x : ℝ) := Real.log (x+h) - Real.log x

theorem bridgeLogGain_strictConvex {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    StrictConvexOn ℝ (Ici c) (bridgeLogGain h) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ici c)
  · intro x hx
    have h1 : ContinuousOn (fun y => Real.log (y+h)) (Ici c) :=
      Real.continuousOn_log.comp' (continuousOn_id.add continuousOn_const)
        (fun y hy => by
          have hy' : c ≤ y := hy
          have hp : 0 < y+h := by linarith
          exact hp.ne')
    have h2 : ContinuousOn (fun y => Real.log y) (Ici c) :=
      Real.continuousOn_log.mono (fun y hy => (hc.trans_le hy).ne')
    exact (h1.sub h2) x hx
  · intro x hx
    have hxp : 0 < x := hc.trans_le hx
    have hxh : 0 < x+h := by positivity
    have hderivFormula (y : ℝ) (hy : 0 < y) :
        deriv (bridgeLogGain h) y = (y+h)⁻¹ - y⁻¹ := by
      have hyh : y+h ≠ 0 := by positivity
      change deriv (fun x : ℝ => Real.log (x+h)-Real.log x) y = _
      have hA : HasDerivAt (fun x : ℝ => Real.log (x+h)) (y+h)⁻¹ y := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log hyh).comp y ((hasDerivAt_id' y).add_const h)
      have hB : HasDerivAt (fun x : ℝ => Real.log x) y⁻¹ y :=
        Real.hasDerivAt_log hy.ne'
      change deriv ((fun x : ℝ => Real.log (x+h)) - (fun x => Real.log x)) y = _
      rw [deriv_sub hA.differentiableAt hB.differentiableAt, hA.deriv, hB.deriv]
    have hloc : deriv (bridgeLogGain h) =ᶠ[𝓝 x]
        fun y => (y+h)⁻¹ - y⁻¹ := by
      filter_upwards [eventually_gt_nhds hxp] with y hy
      exact hderivFormula y hy
    have hd2 : deriv^[2] (bridgeLogGain h) x = x⁻¹ ^ 2 - (x+h)⁻¹ ^ 2 := by
      change deriv (deriv (bridgeLogGain h)) x = _
      rw [hloc.deriv_eq]
      have ha : HasDerivAt (fun y : ℝ => (y+h)⁻¹) (-((x+h)^2)⁻¹) x := by
        have hadd : HasDerivAt (fun y : ℝ => y+h) 1 x :=
          (hasDerivAt_id' x).add_const h
        simpa [Function.comp_def] using (hasDerivAt_inv (x := x+h) hxh.ne').comp x hadd
      have hb : HasDerivAt (fun y : ℝ => y⁻¹) (-((x)^2)⁻¹) x :=
        hasDerivAt_inv hxp.ne'
      have hs : HasDerivAt (fun y : ℝ => (y+h)⁻¹-y⁻¹)
          (x⁻¹^2-(x+h)⁻¹^2) x := by
        convert ha.sub hb using 1
        simp [inv_pow]
        ring
      exact hs.deriv
    rw [hd2]
    have hsq : x < x+h := by linarith
    have hInv : (x+h)⁻¹ < x⁻¹ := (inv_lt_inv₀ hxh hxp).2 hsq
    have hInv0 : 0 < (x+h)⁻¹ := inv_pos.2 hxh
    have hInvx : 0 < x⁻¹ := inv_pos.2 hxp
    nlinarith [mul_pos hInv0 (sub_pos.mpr hInv)]

private theorem bridgeLogGain_continuousOn {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    ContinuousOn (bridgeLogGain h) (Ici c) := by
  have h1 : ContinuousOn (fun y => Real.log (y+h)) (Ici c) :=
    Real.continuousOn_log.comp' (continuousOn_id.add continuousOn_const)
      (fun y hy => by
        have hy' : c ≤ y := hy
        have hp : 0 < y+h := by linarith
        exact hp.ne')
  have h2 : ContinuousOn (fun y => Real.log y) (Ici c) :=
    Real.continuousOn_log.mono (fun y hy => (hc.trans_le hy).ne')
  exact h1.sub h2

private theorem spectralVariance_closed (q : ℕ) (r l : ℝ) :
    spectralVariance q r l = (q:ℝ)/3 + r/4 + l/12 := by
  unfold spectralVariance
  rw [scale_sum.tsum_eq, odd_scale_sum.tsum_eq, even_scale_sum.tsum_eq]
  ring

private theorem bridgeLogGain_log_div {h x : ℝ} (hx : 0 < x) (hh : 0 < h) :
    bridgeLogGain h x = Real.log ((x+h)/x) := by
  rw [bridgeLogGain, Real.log_div (by linarith : x+h ≠ 0) hx.ne']

private theorem bridgeLogGain_nonneg_bound {c h x : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hcx : c ≤ x) :
    0 ≤ bridgeLogGain h x ∧ bridgeLogGain h x ≤ bridgeLogGain h c := by
  have hx : 0 < x := hc.trans_le hcx
  have hxhh : 0 < x+h := by linarith
  have hratio : 1 ≤ (x+h)/x := by
    rw [le_div_iff₀ hx]
    nlinarith
  have hratioC : (x+h)/x ≤ (c+h)/c := by
    apply (div_le_div_iff₀ hx hc).2
    nlinarith
  rw [bridgeLogGain_log_div hx hh, bridgeLogGain_log_div hc hh]
  constructor
  · have := Real.log_le_log (by norm_num : (0:ℝ)<1) hratio
    simpa using this
  · exact Real.log_le_log (by positivity) hratioC

private theorem bridgeVariance_integrable {q : ℕ} (z : Space q) (c : ℝ) :
    Integrable (fun w : Space q => c + spectralVariance q
      (r2 (w + (2:ℝ) • z)) (r2 w)) (normalNoise q 2) := by
  have hG : Integrable (gauss (d := q) 2) := integrable_gauss q (by norm_num)
  have hVar := (gain_variance z).1
  have hProd : Integrable (fun w : Space q => gauss 2 w *
      (c + spectralVariance q (r2 (w + (2:ℝ) • z)) (r2 w))) := by
    have hsum := (hG.const_mul c).add hVar
    apply hsum.congr (ae_of_all _ fun w => ?_)
    change c * gauss 2 w + gauss 2 w * spectralVariance q
        (r2 (w + (2:ℝ) • z)) (r2 w) = gauss 2 w *
          (c + spectralVariance q (r2 (w + (2:ℝ) • z)) (r2 w))
    ring
  change Integrable _ ((volume : Measure (Space q)).withDensity
    (fun w => ENNReal.ofReal (gauss 2 w)))
  apply (integrable_withDensity_iff_integrable_smul'
    (μ := (volume : Measure (Space q)))
    (f := fun w => ENNReal.ofReal (gauss 2 w))
    (ENNReal.measurable_ofReal.comp (smooth_gauss (d := q) 2).continuous.measurable)
    (ae_of_all _ fun w => ENNReal.ofReal_lt_top)).2
  convert hProd using 1
  funext w
  rw [ENNReal.toReal_ofReal (gauss_pos w (by norm_num : (0:ℝ)<2)).le, smul_eq_mul]

private theorem bridgeVariance_integral {q : ℕ} (z : Space q) (c : ℝ) :
    (∫ w : Space q, c + spectralVariance q
      (r2 (w + (2:ℝ) • z)) (r2 w) ∂normalNoise q 2) = c + (q:ℝ) + r2 z := by
  have hG : Integrable (gauss (d := q) 2) := integrable_gauss q (by norm_num)
  have hVar := (gain_variance z).1
  change (∫ w : Space q, c + spectralVariance q
      (r2 (w + (2:ℝ) • z)) (r2 w) ∂(volume.withDensity
        (fun w => ENNReal.ofReal (gauss 2 w)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
      (μ := (volume : Measure (Space q)))
      (f := fun w => ENNReal.ofReal (gauss 2 w))
      (ENNReal.measurable_ofReal.comp (smooth_gauss (d := q) 2).continuous.measurable)
      (ae_of_all _ fun w => ENNReal.ofReal_lt_top)
      (fun w : Space q => c + spectralVariance q (r2 (w + (2:ℝ) • z)) (r2 w))]
  have hweight (w : Space q) : (ENNReal.ofReal (gauss 2 w)).toReal = gauss 2 w :=
    ENNReal.toReal_ofReal (gauss_pos w (by norm_num : (0:ℝ)<2)).le
  simp_rw [hweight, smul_eq_mul]
  have hsum := (hG.const_mul c).add hVar
  have hEq : (fun w : Space q => gauss 2 w *
      (c + spectralVariance q (r2 (w + (2:ℝ) • z)) (r2 w))) =
      (fun w => c * gauss 2 w + gauss 2 w *
        spectralVariance q (r2 (w + (2:ℝ) • z)) (r2 w)) := by
    funext w
    ring
  rw [hEq, integral_add (hG.const_mul c) hVar]
  rw [integral_const_mul, integral_gauss q (by norm_num), (gain_variance z).2]
  ring

theorem bridge_log_gain_strict_integral {q : ℕ} (hq : 0 < q) (z : Space q)
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    bridgeLogGain h (c + (q:ℝ) + r2 z) <
      ∫ w : Space q, gauss 2 w * bridgeLogGain h
        (c + spectralVariance q (r2 (w + (2:ℝ) • z)) (r2 w)) := by
  let ν : Measure (Space q) := normalNoise q 2
  let V : Space q → ℝ := fun w => c + spectralVariance q
      (r2 (w + (2:ℝ) • z)) (r2 w)
  have hν : IsProbabilityMeasure ν := by
    unfold ν normalNoise
    exact normalNoise_prob q (by norm_num)
  have hVi : Integrable V ν := by
    simpa [V, ν] using bridgeVariance_integrable z c
  have hVmean : (∫ w, V w ∂ν) = c + (q:ℝ) + r2 z := by
    simpa [V, ν] using bridgeVariance_integral z c
  have hVcont : Continuous V := by
    dsimp [V]
    unfold spectralVariance r2
    fun_prop
  have hVlower : ∀ w, c ≤ V w := by
    intro w
    dsimp [V]
    have hv := spectral_variance_control q (r2_nonneg (w + (2:ℝ) • z)) (r2_nonneg w)
    linarith
  have hgInt : Integrable (bridgeLogGain h ∘ V) ν := by
    have hgm : Measurable (bridgeLogGain h ∘ V) := by
      unfold bridgeLogGain
      exact (Real.measurable_log.comp ((hVcont.add continuous_const).measurable)).sub
        (Real.measurable_log.comp hVcont.measurable)
    apply (integrable_const (bridgeLogGain h c)).mono'
      hgm.aestronglyMeasurable
    filter_upwards with w
    have hb := bridgeLogGain_nonneg_bound hc hh (hVlower w)
    change |bridgeLogGain h (V w)| ≤ bridgeLogGain h c
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hsconv := bridgeLogGain_strictConvex hc hh
  have hj := hsconv.ae_eq_const_or_map_average_lt
    (bridgeLogGain_continuousOn hc hh) isClosed_Ici
    (ae_of_all ν fun w => Set.mem_Ici.mpr (hVlower w)) hVi hgInt
  have havg : (⨍ w, V w ∂ν) = c + (q:ℝ) + r2 z := by
    rw [average_eq_integral]
    exact hVmean
  have hconst : ¬ V =ᵐ[ν] Function.const (Space q) (c + (q:ℝ) + r2 z) := by
    intro hEq
    have hEqVol : V =ᵐ[volume] Function.const (Space q) (c + (q:ℝ) + r2 z) := by
      have hEq' := (ae_withDensity_iff
        (ENNReal.measurable_ofReal.comp (smooth_gauss (d := q) 2).continuous.measurable)).1
        (by
          change V =ᵐ[volume.withDensity (fun w => ENNReal.ofReal (gauss 2 w))]
            Function.const (Space q) (c + (q:ℝ) + r2 z) at hEq
          exact hEq)
      filter_upwards [hEq'] with w hw
      apply hw
      exact (ENNReal.ofReal_pos.mpr (gauss_pos w (by norm_num : (0:ℝ)<2))).ne'
    have hevery := (Continuous.ae_eq_iff_eq (μ := volume) hVcont continuous_const).mp hEqVol
    have hspec : spectralVariance q (r2 ((0:Space q) + (2:ℝ) • z)) (r2 (0:Space q)) =
        (q:ℝ)/3 + r2 z := by
      rw [spectralVariance_closed]
      simp only [zero_add, r2_smul]
      simp [r2]
      ring
    have hzero := congrFun hevery 0
    dsimp [V] at hzero
    rw [hspec] at hzero
    have hqreal : (0:ℝ) < q := by exact_mod_cast hq
    change c + ((q:ℝ)/3 + r2 z) = (c + (q:ℝ)) + r2 z at hzero
    have hqdiv : (q:ℝ)/3 = (q:ℝ) := by linear_combination hzero
    have hqdivlt : (q:ℝ)/3 < (q:ℝ) := by
      rw [div_lt_iff₀ (by norm_num : (0:ℝ)<3)]
      nlinarith
    exact (ne_of_lt hqdivlt) hqdiv
  rcases hj with hconst' | hstrict
  · have hconst'' : V =ᵐ[ν] Function.const (Space q) (c + (q:ℝ) + r2 z) := by
      simpa [havg] using hconst'
    exact (hconst hconst'').elim
  · rw [havg] at hstrict
    have hIntEq : (∫ w, bridgeLogGain h (V w) ∂ν) =
        ∫ w, gauss 2 w * bridgeLogGain h (V w) := by
      change (∫ w, bridgeLogGain h (V w) ∂((volume : Measure (Space q)).withDensity
        (fun w => ENNReal.ofReal (gauss 2 w)))) = _
      rw [integral_withDensity_eq_integral_toReal_smul
          (μ := (volume : Measure (Space q)))
          (f := fun w => ENNReal.ofReal (gauss 2 w))
          (ENNReal.measurable_ofReal.comp (smooth_gauss (d := q) 2).continuous.measurable)
          (ae_of_all _ fun w => ENNReal.ofReal_lt_top)
          (fun w : Space q => bridgeLogGain h (V w))]
      have hweight (w : Space q) : (ENNReal.ofReal (gauss 2 w)).toReal = gauss 2 w :=
        ENNReal.toReal_ofReal (gauss_pos w (by norm_num : (0:ℝ)<2)).le
      simp_rw [hweight, smul_eq_mul]
    rw [average_eq_integral] at hstrict
    rw [hIntEq] at hstrict
    exact hstrict

private theorem bridgeLogGain_weighted_integrable {q : ℕ} (z : Space q)
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    Integrable (fun w : Space q => gauss 2 w * bridgeLogGain h
      (c + spectralVariance q (r2 (w + (2:ℝ) • z)) (r2 w))) := by
  let V : Space q → ℝ := fun w => c + spectralVariance q
      (r2 (w + (2:ℝ) • z)) (r2 w)
  have hG : Integrable (gauss (d := q) 2) := integrable_gauss q (by norm_num)
  have hVlower : ∀ w, c ≤ V w := by
    intro w
    dsimp [V]
    have hv := spectral_variance_control q (r2_nonneg (w + (2:ℝ) • z)) (r2_nonneg w)
    linarith
  have hmeas : Measurable (fun w : Space q => gauss 2 w * bridgeLogGain h (V w)) := by
    have hV : Measurable V := by
      unfold V spectralVariance r2
      fun_prop
    unfold bridgeLogGain
    exact (smooth_gauss (d := q) 2).continuous.measurable.mul
      ((Real.measurable_log.comp (hV.add measurable_const)).sub
        (Real.measurable_log.comp hV))
  apply (hG.const_mul (bridgeLogGain h c)).mono' hmeas.aestronglyMeasurable
  filter_upwards with w
  have hb := bridgeLogGain_nonneg_bound hc hh (hVlower w)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos w (by norm_num : (0:ℝ)<2)),
    abs_of_nonneg hb.1]
  calc
    gauss 2 w * bridgeLogGain h (V w) ≤ gauss 2 w * bridgeLogGain h c :=
      mul_le_mul_of_nonneg_left hb.2 (gauss_pos w (by norm_num : (0:ℝ)<2)).le
    _ = bridgeLogGain h c * gauss 2 w := by ring

theorem bridge_gain_strict {q : ℕ} {μ : ℝ → ℝ → Measure ℝ}
    (h : SpectralFamily q μ) (hq : 0 < q) {c : ℝ≥0} (hc : c ≠ 0)
    (t : ℝ≥0) (ht : 0 < t) (z : Space q) :
    Real.log ((c:ℝ)+q+r2 z+t) - Real.log ((c:ℝ)+q+r2 z) <
      2*((∫ w, bridgeTerm (noiseEntropy (spectralDensity μ (c+t))) ((2:ℝ) • z) 1 w) -
         (∫ w, bridgeTerm (noiseEntropy (spectralDensity μ c)) ((2:ℝ) • z) 1 w)) := by
  have hcR : 0 < (c:ℝ) := by positivity
  have hct : c+t ≠ 0 := by positivity
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  let a := bridgeTerm (noiseEntropy (spectralDensity μ c)) ((2:ℝ) • z) 1
  let b := bridgeTerm (noiseEntropy (spectralDensity μ (c+t))) ((2:ℝ) • z) 1
  let V : Space q → ℝ := fun w => (c:ℝ) + spectralVariance q
      (r2 (w + (2:ℝ) • z)) (r2 w)
  have ha : Integrable a := bridge_finite (spectral_densities h hc) _ _
  have hb : Integrable b := bridge_finite (spectral_densities h hct) _ _
  have hgi : Integrable (fun w : Space q => gauss 2 w * bridgeLogGain (t:ℝ) (V w)) :=
    bridgeLogGain_weighted_integrable z hcR htR
  have hgi2 : Integrable (fun w : Space q => 2 * (b w-a w)) :=
    (hb.sub ha).const_mul 2
  have hpw : ∀ w, gauss 2 w * bridgeLogGain (t:ℝ) (V w) ≤ 2 * (b w-a w) := by
    intro w
    let v : ℝ≥0 := ⟨V w, by
      dsimp [V]
      have hv := spectral_variance_control q (r2_nonneg (w + (2:ℝ) • z)) (r2_nonneg w)
      linarith⟩
    have hv : v ≠ 0 := by
      have hvpos : 0 < (v:ℝ) := by
        change 0 < V w
        dsimp [V]
        have hs := spectral_variance_control q (r2_nonneg (w + (2:ℝ) • z)) (r2_nonneg w)
        linarith
      exact ne_of_gt (by exact_mod_cast hvpos)
    have hr := spectral_gain h hc hv t (r2_nonneg (w + (2:ℝ) • z)) (r2_nonneg w)
    have hcancel : (v:ℝ) - ((c:ℝ) + spectralVariance q
        (r2 (w + (2:ℝ) • z)) (r2 w)) = 0 := by
      change ((c:ℝ) + spectralVariance q (r2 (w + (2:ℝ) • z)) (r2 w)) -
        ((c:ℝ) + spectralVariance q (r2 (w + (2:ℝ) • z)) (r2 w)) = 0
      ring
    rw [hcancel, zero_mul, add_zero] at hr
    have hmul := mul_le_mul_of_nonneg_left hr (gauss_pos w (by norm_num : (0:ℝ)<2)).le
    have hvco : (v:ℝ) = V w := by rfl
    have hmul' : gauss 2 w * bridgeLogGain (t:ℝ) (V w) ≤
        gauss 2 w * (2 * (noiseEntropy (spectralDensity μ (c+t))
          (r2 (w + (2:ℝ) • z)) (r2 w) -
          noiseEntropy (spectralDensity μ c) (r2 (w + (2:ℝ) • z)) (r2 w))) := by
      simpa [bridgeLogGain, hvco] using hmul
    exact hmul'.trans_eq (by simp [a,b,bridgeTerm,one_smul]; ring)
  have hmono := integral_mono_ae hgi hgi2 (ae_of_all _ hpw)
  have hstrict := bridge_log_gain_strict_integral hq z hcR htR
  have hInt : (∫ w, 2 * (b w-a w)) = 2*((∫ w, b w)-(∫ w, a w)) := by
    rw [integral_const_mul, integral_sub hb ha]
  rw [hInt] at hmono
  exact lt_of_lt_of_le hstrict hmono

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

theorem brownianPsi_strict_gain
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P)
    (hq : 0 < q) {c : ℝ≥0} (hc : c ≠ 0) (t : ℝ≥0) (ht : 0 < t)
    (z : Space q) :
    Real.log ((c:ℝ)+q+r2 z+t) - Real.log ((c:ℝ)+q+r2 z) <
      2*(brownianPsi P B (c+t) z - brownianPsi P B c z) := by
  have hct : c+t ≠ 0 := by positivity
  obtain ⟨μ, hs⟩ := spectral_existence q
  rw [psi_decomposition hB hi hct, psi_decomposition hB hi hc,
    sub_sub_sub_cancel_right]
  unfold endpointAverage
  rw [integral_congr_ae (endpoint_identification hc (brownian_spectrum hB hi c) hs z),
      integral_congr_ae (endpoint_identification hct (brownian_spectrum hB hi (c+t)) hs z)]
  exact bridge_gain_strict hs hq hc t ht z

#print axioms bridge_log_gain_strict_integral
#print axioms bridge_gain_strict
#print axioms brownianPsi_strict_gain

end
end Landau.Sharp
