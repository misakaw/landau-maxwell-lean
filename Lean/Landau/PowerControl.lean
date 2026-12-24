module

public import Landau.SobolevCutoff

@[expose] public section

/-! Removing spatial cutoffs and transferring power bounds to an L¹ limit. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {f : Space d → ℝ} {C L p B : ℝ}

theorem PowerControl.from_lintegral (h : Density f) (hp : 0 ≤ p)
    {R : ℝ≥0∞} (hr : R ≠ ⊤)
    (hb : (∫⁻ x, ENNReal.ofReal ((f x)^p)) ≤ R) : PowerControl f p R.toReal := by
  have hn : 0 ≤ᵐ[volume] (fun x => (f x)^p) :=
    ae_of_all _ fun x => Real.rpow_nonneg (h.nonneg x) _
  have hm : AEStronglyMeasurable (fun x => (f x)^p) volume :=
    (Real.continuous_rpow_const hp).comp_aestronglyMeasurable h.integrable.aestronglyMeasurable
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt (lt_top_iff_ne_top.mpr hr))⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact ENNReal.toReal_mono hr hb

theorem power_fatou {F : ℕ → Space d → ℝ} (hp : 0 ≤ p)
    (hm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    {R : ℝ≥0∞} (hR : ∀ n, (∫⁻ x, ENNReal.ofReal ((F n x)^p)) ≤ R) :
    (∫⁻ x, ENNReal.ofReal ((f x)^p)) ≤ R := by
  let G (n : ℕ) (x : Space d) := ENNReal.ofReal ((F n x)^p)
  have hg (n : ℕ) : AEMeasurable (G n) volume :=
    ((Real.continuous_rpow_const hp).comp_aestronglyMeasurable
      (hm n)).aemeasurable.ennreal_ofReal
  have hu := lintegral_liminf_le' (u := atTop) hg
  refine le_trans ?_ (hu.trans (liminf_le_of_frequently_le
    ((Eventually.of_forall hR).frequently)))
  apply le_of_eq
  refine lintegral_congr_ae ?_
  filter_upwards [hl] with x hx
  exact (ENNReal.tendsto_ofReal
    (((Real.continuous_rpow_const hp).tendsto (f x)).comp hx)).liminf_eq.symm

theorem BVBound.uniform_power (hd : 2 ≤ d) (C : ℝ) :
    ∃ p L : ℝ, Real.HolderConjugate d p ∧ 0 ≤ L ∧
      ∀ f : Space d → ℝ, BVBound f C → PowerControl f p L := by
  obtain ⟨B,hb⟩ := D_cut_bound (d := d)
  let p := Real.conjExponent d
  have hp : Real.HolderConjugate d p := Real.HolderConjugate.conjExponent
    (by exact_mod_cast (show 1 < d by omega))
  let R : ℝ≥0∞ := (lintegralPowLePowLIntegralFDerivConst (volume : Measure (Space d)) p : ℝ≥0∞) *
    (ENNReal.ofReal (d*(C+|B|)))^p
  have hr : R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_lt_top_of_nonneg hp.symm.nonneg ENNReal.ofReal_ne_top).ne
  refine ⟨p,R.toReal,hp,ENNReal.toReal_nonneg,fun f h =>
    PowerControl.from_lintegral h.toDensity hp.symm.nonneg hr ?_⟩
  apply power_fatou (F := fun n x => f x * cut n x) hp.symm.nonneg
    (fun n => (h.smooth.continuous.mul (smooth_cut n).continuous).aestronglyMeasurable)
  · exact ae_of_all _ fun x => by simpa using (cut_limit x).const_mul (f x)
  · exact fun n => h.truncated_power (abs_nonneg B)
      (fun i n x => (hb i n x).trans (le_abs_self _)) hp n

theorem PowerControl.of_L1 {F : ℕ → Space d → ℝ} (h : Density f) (hp : 0 ≤ p) (hl : 0 ≤ L)
    (hf : ∀ n, Density (F n)) (hc : ∀ n, PowerControl (F n) p L)
    (ht : Tendsto (fun n => ∫ x, |F n x - f x|) atTop (𝓝 0)) :
    PowerControl f p L := by
  have hi : Tendsto (fun n => eLpNorm (F n - f) 1 volume) atTop (𝓝 0) := by
    have he (n : ℕ) : eLpNorm (F n - f) 1 volume =
        ENNReal.ofReal (∫ x, |F n x-f x|) := by
      have hv := (hf n).integrable.sub h.integrable
      rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hv]
      simp only [Pi.sub_apply,Real.norm_eq_abs]
    simp_rw [he]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  obtain ⟨u,_,hu⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hi).exists_seq_tendsto_ae
  have hb (n : ℕ) : (∫⁻ x, ENNReal.ofReal ((F (u n) x)^p)) ≤ ENNReal.ofReal L := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hc (u n)).integrable
      (ae_of_all _ fun x => Real.rpow_nonneg ((hf _).nonneg x) _)]
    exact ENNReal.ofReal_le_ofReal (hc _).bound
  have hx := from_lintegral h hp ENNReal.ofReal_ne_top
    (power_fatou hp (fun n => (hf (u n)).integrable.aestronglyMeasurable) hu hb)
  rwa [ENNReal.toReal_ofReal hl] at hx

end
end Landau.Velocity
