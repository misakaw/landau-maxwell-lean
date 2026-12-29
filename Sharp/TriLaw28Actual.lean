module
public import Sharp.TriLaw28Clip
public import Sharp.TriLaw28Continuity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.style.haveILetI false

namespace TriLaw

def cosineGeneratorActual (μ : Measure Point) (z k : Point) (t : ℝ) : ℝ :=
  pairing (tagLaw μ z 1 t)
    (Landau.Velocity.backward (prescribed μ t) (HighLaw28.cosineWave k))

def sineGeneratorActual (μ : Measure Point) (z k : Point) (t : ℝ) : ℝ :=
  pairing (tagLaw μ z 1 t)
    (Landau.Velocity.backward (prescribed μ t) (HighLaw28.sineWave k))

private theorem wave_norm (k x : Point) : ‖wave k x‖ = 1 := by
  unfold wave
  rw [show Complex.I*(HighLaw28.phase k x:ℂ) =
    (HighLaw28.phase k x:ℂ)*Complex.I by ring]
  simp [Complex.norm_exp_ofReal_mul_I]

private theorem probability_finite {ρ : Measure Point} (hp : IsProbabilityMeasure ρ) :
    IsFiniteMeasure ρ := by
  constructor
  rw [hp.measure_univ]
  exact ENNReal.one_lt_top

theorem characteristic_components (μ : Measure Point) (z k : Point) (t : ℝ)
    (hp : IsProbabilityMeasure (tagLaw μ z 1 t)) :
    (characteristic μ z k t).re = cosineCharacteristic μ z k t ∧
      (characteristic μ z k t).im = sineCharacteristic μ z k t := by
  let ρ := tagLaw μ z 1 t
  letI : IsProbabilityMeasure ρ := hp
  letI : IsFiniteMeasure ρ := probability_finite hp
  have hW : Integrable (wave k) ρ := by
    apply Integrable.of_bound (wave_continuous k).aestronglyMeasurable 1
    filter_upwards [] with x
    rw [wave_norm]
  constructor
  · change (∫ x, wave k x ∂ρ).re = ∫ x, HighLaw28.cosineWave k x ∂ρ
    exact (integral_re hW).symm.trans (integral_congr_ae (ae_of_all _ fun x => by
      change (wave k x).re = _
      rw [wave_split]
      simp))
  · change (∫ x, wave k x ∂ρ).im = ∫ x, HighLaw28.sineWave k x ∂ρ
    exact (integral_im hW).symm.trans (integral_congr_ae (ae_of_all _ fun x => by
      change (wave k x).im = _
      rw [wave_split]
      simp))

theorem generator_components (μ : Measure Point) (z k : Point) (t : ℝ)
    (hp : IsProbabilityMeasure (tagLaw μ z 1 t))
    (h2 : SecondMoments (tagLaw μ z 1 t))
    (hM : Allowed (prescribed μ t)) :
    (generator μ z k t).re = cosineGeneratorActual μ z k t ∧
      (generator μ z k t).im = sineGeneratorActual μ z k t := by
  let ρ := tagLaw μ z 1 t
  letI : IsProbabilityMeasure ρ := hp
  letI : IsFiniteMeasure ρ := probability_finite hp
  have hI : Integrable (generatorIntegrand (prescribed μ t) k) ρ :=
    generatorIntegrand_integrable ρ h2 (prescribed μ t) k hM
  constructor
  · change (∫ x, generatorIntegrand (prescribed μ t) k x ∂ρ).re = _
    exact (integral_re hI).symm.trans (integral_congr_ae (ae_of_all _ fun x => by
      change (generatorIntegrand (prescribed μ t) k x).re = _
      rw [generatorIntegrand_split]
      simp))
  · change (∫ x, generatorIntegrand (prescribed μ t) k x ∂ρ).im = _
    exact (integral_im hI).symm.trans (integral_congr_ae (ae_of_all _ fun x => by
      change (generatorIntegrand (prescribed μ t) k x).im = _
      rw [generatorIntegrand_split]
      simp))

/-- Exact complex interval balance for the physical tagged law, including
the endpoint at time zero. -/
theorem characteristic_balance_zero (μ : Measure Point) (z k : Point)
    (hμ : Standard μ) {b : ℝ} (hb : 0 ≤ b) :
    characteristic μ z k b - characteristic μ z k 0 =
      ∫ t in Icc (0:ℝ) b, generator μ z k t := by
  let ν := tagLaw μ z 1
  let M := prescribed μ
  have hl : LinearLaw M ν := HighLaw28.tagLaw_linear (by norm_num : 2 ≤ 3) μ z hμ
  have hM : ∀ t, 0 ≤ t → Allowed (M t) := by
    intro t ht
    exact hμ.prescribed_allowed (by norm_num : 2 ≤ 3) ht
  obtain ⟨Ccos,hCcos,hclipC⟩ := cosine_clip_backward_bound k
  obtain ⟨Csin,hCsin,hclipS⟩ := sine_clip_backward_bound k
  have hfC : ContDiff ℝ ∞ (HighLaw28.cosineWave k) := by
    unfold HighLaw28.cosineWave HighLaw28.phase
    fun_prop
  have hfS : ContDiff ℝ ∞ (HighLaw28.sineWave k) := by
    unfold HighLaw28.sineWave HighLaw28.phase
    fun_prop
  have hvalC : ∀ v, |HighLaw28.cosineWave k v| ≤ 1 := fun v => Real.abs_cos_le_one _
  have hvalS : ∀ v, |HighLaw28.sineWave k v| ≤ 1 := fun v => Real.abs_sin_le_one _
  have hcos := smooth_wave_balance hl hM (HighLaw28.cosineWave k) hfC hvalC
    ⟨Ccos,hCcos,fun N hN n v => hclipC N hN n v⟩ hb
  have hsin := smooth_wave_balance hl hM (HighLaw28.sineWave k) hfS hvalS
    ⟨Csin,hCsin,fun N hN n v => hclipS N hN n v⟩ hb
  have hGc : ContinuousOn (fun t => generator μ z k t) (Icc 0 b) := by
    have h := generator_joint_continuous μ z hμ (T:=b) (K:={k}) isCompact_singleton
    exact h.comp (f:=fun t : ℝ => (t,k))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, Set.mem_singleton _⟩)
  have hGI : IntegrableOn (fun t => generator μ z k t) (Icc 0 b) :=
    hGc.integrableOn_Icc
  have hGC (t : ℝ) (ht : t ∈ Icc (0:ℝ) b) :
      (generator μ z k t).re =
        pairing (ν t) (Landau.Velocity.backward (M t) (HighLaw28.cosineWave k)) := by
    have hp : IsProbabilityMeasure (ν t) := hl.prob t ht.1
    exact (generator_components μ z k t hp (hl.second t ht.1) (hM t ht.1)).1
  have hGS (t : ℝ) (ht : t ∈ Icc (0:ℝ) b) :
      (generator μ z k t).im =
        pairing (ν t) (Landau.Velocity.backward (M t) (HighLaw28.sineWave k)) := by
    have hp : IsProbabilityMeasure (ν t) := hl.prob t ht.1
    exact (generator_components μ z k t hp (hl.second t ht.1) (hM t ht.1)).2
  have hcharB := characteristic_components μ z k b (hl.prob b hb)
  have hchar0 := characteristic_components μ z k 0 (hl.prob 0 le_rfl)
  have hIntRe : (∫ t in Icc (0:ℝ) b, generator μ z k t).re =
      ∫ t in Icc (0:ℝ) b, (generator μ z k t).re := (integral_re hGI).symm
  have hIntIm : (∫ t in Icc (0:ℝ) b, generator μ z k t).im =
      ∫ t in Icc (0:ℝ) b, (generator μ z k t).im := (integral_im hGI).symm
  apply Complex.ext
  · rw [show (characteristic μ z k b - characteristic μ z k 0).re =
        cosineCharacteristic μ z k b - cosineCharacteristic μ z k 0 by
          rw [Complex.sub_re, hcharB.1, hchar0.1], hIntRe]
    rw [setIntegral_congr_fun measurableSet_Icc (fun t ht => hGC t ht)]
    exact hcos
  · rw [show (characteristic μ z k b - characteristic μ z k 0).im =
        sineCharacteristic μ z k b - sineCharacteristic μ z k 0 by
          rw [Complex.sub_im, hcharB.2, hchar0.2], hIntIm]
    rw [setIntegral_congr_fun measurableSet_Icc (fun t ht => hGS t ht)]
    exact hsin

theorem characteristic_interval (μ : Measure Point) (z k : Point)
    (hμ : Standard μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    characteristic μ z k b - characteristic μ z k a =
      ∫ t in a..b, generator μ z k t := by
  have hzeroB := characteristic_balance_zero μ z k hμ (ha.trans hab)
  have hzeroA := characteristic_balance_zero μ z k hμ ha
  have hline : ContinuousOn (fun t => generator μ z k t) (Icc (0:ℝ) b) := by
    have h := generator_joint_continuous μ z hμ (T:=b) (K:={k}) isCompact_singleton
    exact h.comp (f:=fun t : ℝ => (t,k))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, Set.mem_singleton _⟩)
  have hIntB : IntervalIntegrable (fun t => generator μ z k t) volume 0 b :=
    hline.intervalIntegrable_of_Icc (ha.trans hab)
  have hIntA : IntervalIntegrable (fun t => generator μ z k t) volume 0 a :=
    (hline.mono (Icc_subset_Icc le_rfl hab)).intervalIntegrable_of_Icc ha
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (ha.trans hab)] at hzeroB
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha] at hzeroA
  calc
    characteristic μ z k b - characteristic μ z k a =
        (characteristic μ z k b-characteristic μ z k 0) -
          (characteristic μ z k a-characteristic μ z k 0) := by ring
    _ = (∫ t in (0:ℝ)..b, generator μ z k t) -
          (∫ t in (0:ℝ)..a, generator μ z k t) := by rw [hzeroB,hzeroA]
    _ = ∫ t in a..b, generator μ z k t := by
      rw [← intervalIntegral.integral_interval_sub_left hIntB hIntA]

end TriLaw
end
end Landau.Sharp
