module
public import Sharp.Scores
public import Landau.Isotropic
public import Sharp.ObservationMean

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def normalNoise (d : ℕ) (s : ℝ) := densityMeasure (gauss (d := d) s)

def observe {d : ℕ} {Ω : Type*} (Y : Ω → Space d) (r : ℝ)
    (p : Ω × Space d) : Space d := p.2 + r • Y p.1

theorem normalNoise_prob (d : ℕ) {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (normalNoise d s) := by
  constructor
  unfold normalNoise densityMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gauss d hs)
      (ae_of_all _ fun x => (gauss_pos x hs).le), integral_gauss d hs,
    ENNReal.ofReal_one]

theorem observe_law {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure (Space d)} [IsProbabilityMeasure μ] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Space d}
    (hy : MeasurePreserving Y P μ) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    MeasurePreserving (observe Y r) (P.prod (normalNoise d s))
      (law (logMix μ r s)) := by
  have := normalNoise_prob d hs
  have := prob_logMix μ r hs
  have hmeas : Measurable (observe Y r) := by
    unfold observe
    have := hy.measurable
    fun_prop
  refine ⟨hmeas, ?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : Continuous f := f.continuous
  have hcompact : HasCompactSupport f := f.2
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuous hf
  have hsrc : Integrable (fun p : Ω × Space d => f (observe Y r p))
      (P.prod (normalNoise d s)) := by
    refine (integrable_const B).mono' (hf.measurable.comp hmeas).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    simpa only [Real.norm_eq_abs] using hB (observe Y r p)
  let a := ∫ p : Ω × Space d, f (observe Y r p) ∂(P.prod (normalNoise d s))
  have hmean : Mean (P.prod (normalNoise d s)) a
      (fun p : Ω × Space d => (1:ℝ)*f (observe Y r p)) := by
    refine ⟨hsrc.congr (ae_of_all _ fun p => by simp [observe]), ?_⟩
    dsimp [a]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by simp
  have hobs := weighted_observation hy.measurable r hs
    (F := fun _ : Ω => (1:ℝ)) (G := f) hmean
  have hkernel (x : Space d) :
      (∫ w, kernel r s x (Y w) * (1:ℝ) ∂P) = mix μ r s x := by
    have hk : Mean μ (mix μ r s x) (kernel r s x) :=
      ⟨integrable_kernel_right x r μ hs, rfl⟩
    simpa only [mul_one] using (hk.preserving hy).value
  rw [integral_map hmeas.aemeasurable hf.aestronglyMeasurable,law_integral (smooth_logMix μ r hs) f]
  change a = _
  rw [← hobs.value]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [exp_logMix μ r hs,hkernel]

end
end Landau.Sharp
