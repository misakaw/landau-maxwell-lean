module

public import Landau.PositiveTime
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

/-! Hölder control of the mass of a small set and a canonical representative. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {f : Space d → ℝ} {C L p B : ℝ}

variable {μ : Measure (Space d)} {U : Set (Space d)}

theorem PowerControl.memLp (h : PowerControl f p L) (hf : Density f) (hp : 0 < p) :
    MemLp f (ENNReal.ofReal p) volume := by
  have hp' := (ENNReal.ofReal_pos.mpr hp).ne'
  apply (memLp_norm_rpow_iff hf.integrable.aestronglyMeasurable hp'
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.div_self hp' ENNReal.ofReal_ne_top,memLp_one_iff_integrable,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs,abs_of_nonneg (hf.nonneg _)]
  exact h.integrable

theorem Density.set_mass (hf : Density f) (hs : MeasurableSet U) :
    densityMeasure f U = ENNReal.ofReal (∫ x in U, f x) := by
  rw [densityMeasure,withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (ae_of_all _ hf.nonneg)]

theorem PowerControl.small_set (h : PowerControl f p L) (hf : Density f)
    {q : ℝ} (hp : Real.HolderConjugate q p)
    (hs : MeasurableSet U) (hu : volume U ≠ ⊤) :
    densityMeasure f U ≤ ENNReal.ofReal ((volume.real U)^(1/q) * L^(1/p)) := by
  let _ := isFiniteMeasure_restrict.mpr hu
  have hv := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict U)
    (f := fun _ => (1:ℝ)) (g := f) hp (ae_of_all _ fun _ => zero_le_one)
    (ae_of_all _ hf.nonneg) (memLp_const _) ((h.memLp hf hp.symm.pos).restrict U)
  simp only [one_mul,Real.one_rpow,setIntegral_const,smul_eq_mul,mul_one] at hv
  have hn (x) := Real.rpow_nonneg (hf.nonneg x) p
  have hb := (setIntegral_le_integral (s := U) h.integrable
    (ae_of_all _ hn)).trans h.bound
  rw [hf.set_mass hs]
  refine ENNReal.ofReal_le_ofReal (hv.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg hn) hb hp.symm.one_div_nonneg) (by positivity)

def canonicalDensity (μ : Measure (Space d)) (x : Space d) :=
  (μ.rnDeriv volume x).toReal

theorem canonical_density [IsFiniteMeasure μ] (ha : μ ≪ volume) :
    Density (canonicalDensity μ) ∧ μ = densityMeasure (canonicalDensity μ) := by
  have he : (fun x => ENNReal.ofReal (canonicalDensity μ x)) =ᵐ[volume] μ.rnDeriv volume := by
    filter_upwards [μ.rnDeriv_lt_top volume] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hn (x) : 0 ≤ canonicalDensity μ x := ENNReal.toReal_nonneg
  refine ⟨⟨⟨(μ.measurable_rnDeriv volume).ennreal_toReal.aestronglyMeasurable,?_⟩,hn⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn),lintegral_congr_ae he,
      Measure.lintegral_rnDeriv ha]
    exact measure_lt_top _ _
  · rw [densityMeasure,withDensity_congr_ae he,μ.withDensity_rnDeriv_eq volume ha]

theorem ac_of_small_open [IsFiniteMeasure μ] {q : ℝ} (hq : 0 < q) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ U, IsOpen U → volume U ≠ ⊤ →
      μ U ≤ ENNReal.ofReal ((volume.real U)^(1/q) * K)) : μ ≪ volume := by
  intro A hA
  have he : Tendsto (fun y : ℝ => ENNReal.ofReal (y^(1/q) * K)) (𝓝[>] 0) (𝓝 0) := by
    have hq' := one_div_pos.mpr hq
    have hv := ENNReal.tendsto_ofReal (((Real.continuous_rpow_const hq'.le).tendsto 0).mul_const K)
    rw [Real.zero_rpow hq'.ne',zero_mul,ENNReal.ofReal_zero] at hv
    exact tendsto_nhdsWithin_of_tendsto_nhds hv
  apply le_antisymm _ bot_le
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := hy
  obtain ⟨U,hAU,hU,hu⟩ := A.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal y)
    (by rw [hA]; exact ENNReal.ofReal_pos.mpr hy')
  have hv : volume.real U ≤ y := ENNReal.toReal_le_of_le_ofReal hy'.le hu.le
  refine (measure_mono hAU).trans ((hb U hU (hu.trans ENNReal.ofReal_lt_top).ne).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hv (one_div_nonneg.mpr hq.le)) hK)

end
end Landau.Velocity
