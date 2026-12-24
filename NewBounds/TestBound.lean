module

public import Landau.Results
public import Landau.WeakApproximation

@[expose] public section

namespace Landau.Velocity.Escape
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {d : ℕ} {μ : Measure (Space d)} {ν : Curve d} {t : ℝ}

/-- A continuous bounded family of one-coordinate lower tests for
the Fisher information. -/
def Tests (φ : Fin d → BoundedContinuousFunction (Space d) ℝ) : Prop :=
  ∀ {u : Space d → ℝ}, IsProbabilityMeasure (law u) → Prepared u →
    ∀ i, (∫ x, φ i x ∂law u) ≤ info u i

theorem smooth_bound (h : MomentFlow ν) (ht : 0 < t)
    {φ : Fin d → BoundedContinuousFunction (Space d) ℝ} (hp : Tests φ) (n : ℕ) :
    (∑ i, smoothedCoeff (diffusivity (ν t)) (regR n) (regS n) i *
        ∫ x, φ i x ∂densityMeasure (mix (ν t) (regR n) (regS n))) ≤
    (JQHL.supremum d t).toReal + d := by
  have hs := h.normal t ht.le
  have := hs.prob
  have hd := h.dim
  have hr := rescaling_reg n
  let r := regR n
  let s := regS n
  let u := logMix (ν t) r s
  let M := smoothedCoeff (diffusivity (ν t)) r s
  have hu : Prepared u := hs.prepared_mix _ hr.2.1
  have hu' : IsProbabilityMeasure (law u) := prob_logMix (ν t) r hr.2.1
  have he : M = diffusion u := (hs.toSecondMoments.mixed_diffusion r hd hr).symm
  have hm : ∀ i, 0 ≤ M i := by
    rw [he]
    exact fun i => (hu.diffusion_pos hd (hs.mixed_standard r hr).trace i).le
  have h₀ : ENNReal.ofReal (smoothedProduction (ν t) r s) ≤ JQHL.supremum d t := by
    rw [← hs.closedD_mix hd hr hu,JQHL.supremum_eq d ht.le]
    exact (h.smoothDatum hr).le_sup t
  have h₁ := ENNReal.toReal_mono ((supremum_bounds hd).finite t ht) h₀
  rw [ENNReal.toReal_ofReal (h.smoothed_nonneg hr ht.le)] at h₁
  rw [hs.measure_mix _ hr.2.1]
  change (∑ i, M i * ∫ x, φ i x ∂law u) ≤ _
  calc
    _ ≤ ∑ i, M i*info u i := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hp hu' hu i) (hm i)
    _ ≤ fisher u M (order d) :=
      le_add_of_nonneg_left (div_nonneg rotation_nonneg (order_pos hd).le)
    _ ≤ _ := sub_le_iff_le_add.mp h₁

theorem weak_bound (h : MomentFlow ν) (ht : 0 < t)
    {φ : Fin d → BoundedContinuousFunction (Space d) ℝ} (hp : Tests φ) :
    (∑ i, diffusivity (ν t) i * ∫ x, φ i x ∂ν t) ≤ (JQHL.supremum d t).toReal + d := by
  have := (h.normal t ht.le).prob
  have hv (i : Fin d) :
      Tendsto (fun n => smoothedCoeff (diffusivity (ν t)) (regR n) (regS n) i)
        atTop (𝓝 (diffusivity (ν t) i)) := by
    simpa only [smoothedCoeff,one_pow,one_mul,add_zero] using
      (((tendsto_regR.pow 2).mul_const (diffusivity (ν t) i)).add tendsto_regS)
  exact le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ =>
    (hv i).mul (mix_pair_tendsto (μ := ν t) (φ i))))
    (Eventually.of_forall (smooth_bound h ht hp))

end
end Landau.Velocity.Escape
