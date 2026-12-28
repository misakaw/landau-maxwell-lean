module
public import Sharp.ObservationLaw
public import Sharp.ObservationMean
public import Sharp.Scores
public import Sharp.AffineStein
public import Sharp.BlurNoise28
public import Sharp.TagRegular

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.style.haveILetI false

variable {d : ℕ} {μ : Measure (Space d)} {s r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Space d}

namespace Blur

theorem normalNoise_second (hs : 0 < s) : SecondMoments (normalNoise d s) := by
  exact ⟨fun i => normal_mem hs i⟩

/-- Equality of smooth log densities follows from equality of their laws. -/
theorem logMix_eq_of_law_eq (hμ : IsProbabilityMeasure μ)
    (hsecond : SecondMoments μ) (r : ℝ) (hs : 0 < s)
    {v : Space d → ℝ} (hv : ContDiff ℝ ∞ v)
    (he : law v = law (logMix μ r s)) : v = logMix μ r s := by
  let u := logMix μ r s
  have hprobv : IsProbabilityMeasure (law v) := he ▸ prob_logMix μ r hs
  letI := hprobv
  letI := prob_logMix μ r hs
  have hρv : Density (fun x => Real.exp (v x)) := by
    refine ⟨?_, fun x => (Real.exp_pos _).le⟩
    have hi : Integrable (fun _ : Space d => (1:ℝ)) (law v) := integrable_const _
    simpa only [mul_one] using (law_integrable hv).mp hi
  have hρu : Density (fun x => Real.exp (u x)) := by
    have hprep := hsecond.prepared_mix_general r hs
    refine ⟨?_, fun x => (Real.exp_pos _).le⟩
    have hi : Integrable (fun _ : Space d => (1:ℝ)) (law u) := integrable_const _
    simpa only [mul_one] using (law_integrable hprep.smooth).mp hi
  have hmeasure : densityMeasure (fun x => Real.exp (v x)) =
      densityMeasure (fun x => Real.exp (u x)) := by
    simpa [densityMeasure, law, u] using he
  have hae : (fun x => Real.exp (v x)) =ᵐ[volume] (fun x => Real.exp (u x)) :=
    hρv.ae_unique hρu hmeasure
  have hfun : (fun x => Real.exp (v x)) = (fun x => Real.exp (u x)) :=
    Measure.eq_of_ae_eq hae hv.continuous.rexp (smooth_logMix μ r hs).continuous.rexp
  funext x
  exact Real.exp_injective (congrFun hfun x)

/-- The score of a Gaussian convolution is dual to its fresh Gaussian noise.
The product law uses variance `s`; `observe` uses the unscaled input factor `r`. -/
theorem score_noise_mean (hμ : IsProbabilityMeasure μ) (hsecond : SecondMoments μ)
    (hy : MeasurePreserving Y P μ) (r : ℝ) (hs : 0 < s) (i : Fin d) :
    Mean (P.prod (normalNoise d s))
      (s * info (logMix μ r s) i)
      (fun p => (-D i (logMix μ r s) (observe Y r p)) * p.2 i) := by
  letI : IsProbabilityMeasure μ := hμ
  let u := logMix μ r s
  let Q := P.prod (normalNoise d s)
  let X := observe Y r
  have hnoiseProb : IsProbabilityMeasure (normalNoise d s) := normalNoise_prob d hs
  letI : IsProbabilityMeasure (normalNoise d s) := hnoiseProb
  letI : IsProbabilityMeasure Q := inferInstance
  have hprep : Prepared u := hsecond.prepared_mix_general r hs
  have hu : IsProbabilityMeasure (law u) := prob_logMix μ r hs
  letI : IsProbabilityMeasure (law u) := hu
  have ho : MeasurePreserving X Q (law u) := by
    simpa [X, u] using observe_law hy r hs
  have hscore : MemLp (fun p : Ω × Space d => D i u (X p)) 2 Q :=
    (hprep.score i).comp_measurePreserving ho
  have hvel : MemLp (fun p : Ω × Space d => X p i) 2 Q :=
    (hprep.velocity i).comp_measurePreserving ho
  have hY : MemLp (fun p : Ω × Space d => Y p.1 i) 2 Q :=
    (hsecond.velocity i).comp_measurePreserving (hy.comp measurePreserving_fst)
  let a₁ := ∫ p : Ω × Space d, (-D i u (X p)) * X p i ∂Q
  let a₂ := ∫ p : Ω × Space d, Y p.1 i * (r * D i u (X p)) ∂Q
  have hm₁ : Mean Q a₁ (fun p => (1:ℝ) * ((-D i u (X p)) * X p i)) := by
    refine ⟨(hscore.neg.integrable_mul hvel).congr (ae_of_all _ fun p => ?_), ?_⟩
    · simp [Pi.mul_apply, neg_mul]
    · dsimp [a₁]
      apply integral_congr_ae
      exact ae_of_all _ fun p => by ring
  have hm₂ : Mean Q a₂ (fun p => Y p.1 i * (r * D i u (X p))) :=
    ⟨hY.integrable_mul (hscore.const_mul r), rfl⟩
  have hw₁ := weighted_observation (F := fun _ : Ω => (1:ℝ))
    (G := fun x => (-D i u x) * x i) hy.measurable r hs hm₁
  have hw₂ := weighted_observation (F := fun w : Ω => Y w i)
    (G := fun x => r * D i u x) hy.measurable r hs hm₂
  have hpost (x : Space d) :
      r * (∫ y, kernel r s x y * y i ∂μ) =
        x i * mix μ r s x + s * D i (mix μ r s) x := by
    have hker : Mean μ (mix μ r s x) (kernel r s x) :=
      ⟨integrable_kernel_right x r μ hs, rfl⟩
    have hky : Integrable (fun y => kernel r s x y * y i) μ := by
      have hbound : ∀ᵐ y ∂μ, ‖kernel r s x y‖ ≤
          (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d := by
        filter_upwards [] with y
        rw [Real.norm_eq_abs, abs_of_pos (kernel_pos x y r hs)]
        exact gauss_bound (x-r • y) hs
      exact (hsecond.velocity i).integrable (by norm_num) |>.bdd_mul
        (smooth_kernel_right x r s).continuous.measurable.aestronglyMeasurable hbound
    have hA : Integrable (fun y => (x i) * kernel r s x y) μ :=
      hker.integrable.const_mul (x i)
    have hB : Integrable (fun y => r * (kernel r s x y * y i)) μ :=
      hky.const_mul r
    have hnoise : Integrable (fun y => kernel r s x y * (x i-r*y i)) μ := by
      have hsplt : (fun y => kernel r s x y * (x i-r*y i)) =
          fun y => (x i) * kernel r s x y - r * (kernel r s x y * y i) := by
        funext y
        ring
      rw [hsplt]
      exact hA.sub hB
    have hder := mean_D_kernel (μ := μ) x r i hs
    have hderVal : D i (mix μ r s) x =
        ∫ y, (-1/s) * (kernel r s x y * (x i-r*y i)) ∂μ := by
      calc
        _ = ∫ y, D i (fun z => kernel r s z y) x ∂μ := hder.value.symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [D_kernel_left]
          ring
    have hnoiseVal :
        (∫ y, kernel r s x y * (x i-r*y i) ∂μ) =
          -s * D i (mix μ r s) x := by
      rw [hderVal, integral_const_mul]
      field_simp
    have hsplit :
        (∫ y, kernel r s x y * (x i-r*y i) ∂μ) =
          x i * mix μ r s x - r * (∫ y, kernel r s x y * y i ∂μ) := by
      calc
        _ = ∫ y, (x i) * kernel r s x y - r * (kernel r s x y * y i) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with y
          ring
        _ = _ := by
          rw [integral_sub hA hB, integral_const_mul, integral_const_mul, hker.value]
    linarith only [hnoiseVal, hsplit]
  have hval : a₁ + a₂ = s * info u i := by
    rw [← hw₁.value, ← hw₂.value]
    have hmix : ∀ x, (∫ w : Ω, kernel r s x (Y w) ∂P) = mix μ r s x := by
      intro x
      exact ((⟨integrable_kernel_right x r μ hs, rfl⟩ : Mean μ
        (mix μ r s x) (kernel r s x)).preserving hy).value
    have hmix1 (x : Space d) :
        (∫ w : Ω, kernel r s x (Y w) * (1:ℝ) ∂P) = mix μ r s x := by
      calc
        _ = ∫ w : Ω, kernel r s x (Y w) ∂P := by
          apply integral_congr_ae
          exact ae_of_all _ fun _ => by simp
        _ = _ := hmix x
    have hky_integrable (x : Space d) : Integrable (fun y => kernel r s x y * y i) μ := by
      have hbound : ∀ᵐ y ∂μ, ‖kernel r s x y‖ ≤
          (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d := by
        filter_upwards [] with y
        rw [Real.norm_eq_abs, abs_of_pos (kernel_pos x y r hs)]
        exact gauss_bound (x-r • y) hs
      exact (hsecond.velocity i).integrable (by norm_num) |>.bdd_mul
        (smooth_kernel_right x r s).continuous.measurable.aestronglyMeasurable hbound
    have hkernelY (x : Space d) :
        (∫ w : Ω, kernel r s x (Y w) * Y w i ∂P) =
          ∫ y, kernel r s x y * y i ∂μ := by
      exact ((⟨hky_integrable x, rfl⟩ : Mean μ
        (∫ y, kernel r s x y * y i ∂μ) (fun y => kernel r s x y * y i)).preserving hy).value
    rw [← integral_add hw₁.integrable hw₂.integrable]
    have heq' :
        (∫ x, (∫ w : Ω, kernel r s x (Y w) * (1:ℝ) ∂P) * ((-D i u x) * x i) +
          (∫ w : Ω, kernel r s x (Y w) * Y w i ∂P) * (r * D i u x)) =
        ∫ x, s * (mix μ r s x) * (D i u x)^2 := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hmix1 x, hkernelY x]
      have hp := hpost x
      have hpos := mix_pos x r μ hs
      have hD : D i u x = (mix μ r s x)⁻¹ * D i (mix μ r s) x :=
        D_log i (smooth_mix r μ hs) (fun z => (mix_pos z r μ hs).ne') x
      have hD' : mix μ r s x * D i u x = D i (mix μ r s) x := by
        rw [hD]
        field_simp [hpos.ne']
      rw [hD]
      field_simp [hpos.ne']
      linear_combination (D i (mix μ r s) x) * hp
    rw [heq']
    have hmul : (fun x => s * mix μ r s x * (D i u x)^2) =
        fun x => s * (mix μ r s x * (D i u x)^2) := by
      funext x
      ring
    rw [hmul, integral_const_mul]
    have hinfo : info u i = ∫ x, mix μ r s x * (D i u x)^2 := by
      rw [info, energy_eq, law_integral (smooth_logMix μ r hs)]
      simp_rw [exp_logMix μ r hs]
    rw [hinfo]
  refine hm₁.add hm₂ |>.change_value ?_ |>.congr ?_
  · exact hval
  · intro p
    dsimp [X]
    change (1:ℝ) * ((-D i u (observe Y r p)) * observe Y r p i) +
      Y p.1 i * (r * D i u (observe Y r p)) =
      (-D i u (observe Y r p)) * p.2 i
    simp only [observe, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Blur
end
end Landau.Sharp
