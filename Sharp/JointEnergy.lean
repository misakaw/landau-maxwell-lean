module
public import Sharp.RawConditional

@[expose] public section
namespace Landau.Sharp
open MeasureTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem joint_energy_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {f : X × ℝ → ℝ} {L : ℝ}
    (hm : Measurable f) (hp : ∀ z, 0 < f z) (hb : ∀ z, f z ≤ L)
    (hi : ∀ x, Integrable (fun y => f (x, y)) volume)
    (he : ∀ x, Integrable (fun y => f (x, y) * Real.log (f (x, y))) volume)
    (h₁ : Integrable (fun x => ∫ y, f (x, y)) μ)
    (h₂ : Integrable (fun x => ∫ y, f (x, y) * Real.log (f (x, y))) μ) :
    Integrable (fun z => f z * Real.log (f z)) (μ.prod volume) := by
  let g : X × ℝ → ℝ := fun z => f z * Real.log (f z)
  let a : ℝ := 2 * |Real.log L|
  have hg : Measurable g := by
    dsimp [g]
    fun_prop
  have hpoint (z : X × ℝ) : |g z| ≤ a * f z - g z := by
    have hfp := hp z
    have hfle := hb z
    have hlogL : Real.log (f z) ≤ Real.log L := Real.log_le_log hfp hfle
    by_cases hlog : 0 ≤ Real.log (f z)
    · have hlogL0 : 0 ≤ Real.log L := hlog.trans hlogL
      dsimp [a]
      rw [abs_of_nonneg (mul_nonneg hfp.le hlog), abs_of_nonneg hlogL0]
      have hmul := mul_le_mul_of_nonneg_left hlogL hfp.le
      nlinarith
    · have hlogneg : Real.log (f z) < 0 := lt_of_not_ge hlog
      dsimp [a]
      rw [abs_of_neg (mul_neg_of_pos_of_neg hfp hlogneg)]
      nlinarith [abs_nonneg (Real.log L), hfp.le]
  have hR (x : X) : Integrable (fun y => a * f (x, y) - g (x, y)) volume :=
    (hi x).const_mul a |>.sub (he x)
  have hRint : Integrable (fun x => a * (∫ y, f (x, y)) - ∫ y, g (x, y)) μ :=
    h₁.const_mul a |>.sub h₂
  have hnorm_meas : StronglyMeasurable (fun x => ∫ y, |g (x, y)| ∂volume) := by
    exact (hg.norm.stronglyMeasurable.integral_prod_right')
  have hnorm_int : Integrable (fun x => ∫ y, |g (x, y)| ∂volume) μ := by
    refine hRint.mono' hnorm_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hle := integral_mono ((he x).abs) (hR x) (fun y => hpoint (x, y))
    rw [integral_sub ((hi x).const_mul a) (he x), integral_const_mul] at hle
    have hnonneg : 0 ≤ ∫ y, |g (x, y)| ∂volume :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun y => abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    simpa [g] using hle
  apply (integrable_prod_iff hg.aestronglyMeasurable).2
  refine ⟨?_, hnorm_int⟩
  filter_upwards with x
  exact he x

end
end Landau.Sharp
