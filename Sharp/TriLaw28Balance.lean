module
public import Sharp.TriLaw28Formula
public import Landau.ClipBound
public import Landau.TimeZero
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option linter.style.haveILetI false

namespace TriLaw

variable {M : ℝ → Point} {ν : Curve 3}

private theorem probability_finite {ρ : Measure Point} (hp : IsProbabilityMeasure ρ) :
    IsFiniteMeasure ρ := by
  constructor
  rw [hp.measure_univ]
  exact ENNReal.one_lt_top

theorem clip_backward_bound (f : Point → ℝ) (hf : ContDiff ℝ ∞ f)
    (hvalue : ∀ v, |f v| ≤ 1) (A S : ℝ) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hback : ∀ M : Point, Allowed M → ∀ v,
      |Landau.Velocity.backward M f v| ≤ A*(1+r2 v))
    (hD : ∀ i v, |D i f v| ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Point, Allowed M → ∀ n v,
      |Landau.Velocity.backward M (clip n f) v| ≤ C*(1+r2 v) := by
  obtain ⟨Ccut,hCcut⟩ := D_cut_bound (d:=3)
  obtain ⟨Cmult,hCmult⟩ := multiplier_bound 3
  have hMunit : Allowed (fun _ : Fin 3 => (1:ℝ)) := by
    constructor
    · intro i; norm_num
    · simp
  have hCcut0 : 0 ≤ Ccut := (abs_nonneg (D 0 (cut 0) 0)).trans (hCcut 0 0 0)
  have hCmult0 : 0 ≤ Cmult :=
    (abs_nonneg (multiplier (fun _ : Fin 3 => (1:ℝ)) 0 0)).trans
      (hCmult _ hMunit.nonneg hMunit.trace 0 0)
  let B : ℝ := Cmult+6*Ccut*S
  let C : ℝ := A+B
  have hC0 : 0 ≤ C := by dsimp [C,B]; positivity
  refine ⟨C,hC0,?_⟩
  intro M hM n v
  have hcut0v : 0 ≤ cut n v := by unfold cut; exact bump.nonneg
  have hcut1v : cut n v ≤ 1 := by unfold cut; exact bump.le_one
  have hfactor0 : 0 ≤ A*(1+r2 v) := mul_nonneg hA (by linarith [r2_nonneg v])
  have hcross : |∑ i, M i*(D i (cut n) v*D i f v)| ≤ 3*Ccut*S := by
    have hcomb := hM.combination (C:=Ccut*S) (fun i => by
      calc
        ‖D i (cut n) v*D i f v‖ =
            abs (D i (cut n) v)*abs (D i f v) := by simp only [norm_mul,Real.norm_eq_abs]
        _ ≤ Ccut*S := by
          calc
            abs (D i (cut n) v)*abs (D i f v) ≤ Ccut*abs (D i f v) :=
              mul_le_mul_of_nonneg_right (hCcut i n v) (abs_nonneg _)
            _ ≤ Ccut*S := mul_le_mul_of_nonneg_left (hD i v) hCcut0)
    calc
      |∑ i, M i*(D i (cut n) v*D i f v)| ≤ (3:ℝ)*(Ccut*S) := by
        simpa [Real.norm_eq_abs] using hcomb
      _ = 3*Ccut*S := by ring
  have hmult : |multiplier M n v*f v| ≤ Cmult := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hvalue v)).trans
      (hCmult M hM.nonneg hM.trace n v)
  have hcross' : |2*∑ i, M i*(D i (cut n) v*D i f v)| ≤ 6*Ccut*S := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    nlinarith [hcross]
  have hcutterm : |cut n v*Landau.Velocity.backward M f v| ≤ A*(1+r2 v) := by
    rw [abs_mul,abs_of_nonneg hcut0v]
    calc
      cut n v*|Landau.Velocity.backward M f v| ≤ cut n v*(A*(1+r2 v)) := mul_le_mul_of_nonneg_left (hback M hM v) hcut0v
      _ ≤ 1*(A*(1+r2 v)) := mul_le_mul_of_nonneg_right hcut1v hfactor0
      _ = A*(1+r2 v) := by ring
  have hformula := backward_clip (M:=M) (n:=n) (x:=v) (f:=f) hf
  have hsum :
      |cut n v*Landau.Velocity.backward M f v + multiplier M n v*f v +
        2*∑ i, M i*(D i (cut n) v*D i f v)| ≤ A*(1+r2 v)+B := by
    have htri1 := abs_add_le (cut n v*Landau.Velocity.backward M f v) (multiplier M n v*f v)
    have htri2 := abs_add_le
      (cut n v*Landau.Velocity.backward M f v + multiplier M n v*f v)
      (2*∑ i, M i*(D i (cut n) v*D i f v))
    dsimp [B]
    nlinarith [htri1,htri2,hcutterm,hmult,hcross']
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [hformula]
  change |cut n v*Landau.Velocity.backward M f v + multiplier M n v*f v +
    2*∑ i, M i*(D i (cut n) v*D i f v)| ≤ C*(1+r2 v)
  dsimp [C,B]
  nlinarith [hsum,hB,r2_nonneg v]

theorem backward_pairing_clip_tendsto
    (ρ : Measure Point) (hm : IsFiniteMeasure ρ) (hm2 : SecondMoments ρ)
    (M : Point) (f : Point → ℝ) (hf : ContDiff ℝ ∞ f)
    (hclip : ∃ C : ℝ, 0 ≤ C ∧ ∀ n v,
      |Landau.Velocity.backward M (clip n f) v| ≤ C*(1+r2 v)) :
    Tendsto (fun n => pairing ρ (Landau.Velocity.backward M (clip n f))) atTop
      (𝓝 (pairing ρ (Landau.Velocity.backward M f))) := by
  letI : IsFiniteMeasure ρ := hm
  obtain ⟨C,hC0,hC⟩ := hclip
  let B : Point → ℝ := fun v => C*(1+r2 v)
  have hB : Integrable B ρ := by
    have h1 : Integrable (fun _ : Point => (1:ℝ)) ρ := integrable_const _
    simpa [B,Pi.add_apply,mul_add] using (h1.add hm2.total.integrable).const_mul C
  have hFn : ∀ n, AEStronglyMeasurable
      (fun v => Landau.Velocity.backward M (clip n f) v) ρ := by
    intro n
    exact (smooth_backward M (clip_smooth n hf)).continuous.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ v ∂ρ,
      ‖Landau.Velocity.backward M (clip n f) v‖ ≤ B v := by
    intro n
    filter_upwards [] with v
    rw [Real.norm_eq_abs]
    exact hC n v
  have hpoint (v : Point) : Tendsto
      (fun n => Landau.Velocity.backward M (clip n f) v) atTop (𝓝 (Landau.Velocity.backward M f v)) := by
    have hc (i : Fin 3) : Tendsto
        (fun n => M i*(D i (cut n) v*D i f v)) atTop (𝓝 0) := by
      simpa using ((D_cut_limit i v).mul_const (D i f v)).const_mul (M i)
    have hcross : Tendsto (fun n => clipCross M n f v) atTop (𝓝 0) := by
      simpa [clipCross] using tendsto_finsetSum Finset.univ (fun i _ => hc i)
    have hlim := (((cut_limit v).mul_const (Landau.Velocity.backward M f v)).add
      ((multiplier_limit v M).mul_const (f v))).add (hcross.const_mul 2)
    have hrewrite : (fun n => Landau.Velocity.backward M (clip n f) v) =
        (fun n => cut n v*Landau.Velocity.backward M f v + multiplier M n v*f v +
          2*clipCross M n f v) := by
      funext n
      exact backward_clip M n v hf
    rw [hrewrite]
    simpa using hlim
  have hlim : ∀ᵐ v ∂ρ, Tendsto
      (fun n => Landau.Velocity.backward M (clip n f) v) atTop (𝓝 (Landau.Velocity.backward M f v)) :=
    ae_of_all _ hpoint
  change Tendsto (fun n => ∫ v, Landau.Velocity.backward M (clip n f) v ∂ρ) atTop
    (𝓝 (∫ v, Landau.Velocity.backward M f v ∂ρ))
  exact tendsto_integral_of_dominated_convergence B hFn hB hbound hlim

theorem pairing_clip_tendsto
    (ρ : Measure Point) (hm : IsFiniteMeasure ρ) (f : Point → ℝ)
    (hf : ContDiff ℝ ∞ f) (hvalue : ∀ v, |f v| ≤ 1) :
    Tendsto (fun n => pairing ρ (clip n f)) atTop (𝓝 (pairing ρ f)) := by
  letI : IsFiniteMeasure ρ := hm
  have hFn : ∀ n, AEStronglyMeasurable (clip n f) ρ := by
    intro n
    exact (clip_smooth n hf).continuous.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ v ∂ρ, ‖clip n f v‖ ≤ (1:ℝ) := by
    intro n
    filter_upwards [] with v
    rw [Real.norm_eq_abs,clip,abs_mul,abs_of_nonneg (by unfold cut; exact bump.nonneg)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by unfold cut; exact bump.le_one)).trans
      (hvalue v)
  have hlim : ∀ᵐ v ∂ρ, Tendsto (fun n => clip n f v) atTop (𝓝 (f v)) := by
    filter_upwards [] with v
    change Tendsto (fun n => cut n v*f v) atTop (𝓝 (f v))
    simpa using (cut_limit v).mul_const (f v)
  change Tendsto (fun n => ∫ v, clip n f v ∂ρ) atTop (𝓝 (∫ v, f v ∂ρ))
  exact tendsto_integral_of_dominated_convergence (fun _ : Point => (1:ℝ))
    hFn (integrable_const 1) hbound hlim

theorem smooth_wave_balance
    (h : LinearLaw M ν) (hM : ∀ t, 0 ≤ t → Allowed (M t))
    (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) (hvalue : ∀ v, |f v| ≤ 1)
    (hclip : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Point, Allowed M → ∀ n v,
      |Landau.Velocity.backward M (clip n f) v| ≤ C*(1+r2 v))
    {b : ℝ} (hb : 0 ≤ b) :
    pairing (ν b) f - pairing (ν 0) f =
      ∫ t in Icc 0 b, pairing (ν t) (Landau.Velocity.backward (M t) f) := by
  obtain ⟨Cgen,hCgen0,hCgen⟩ := hclip
  obtain ⟨Cr,hCr⟩ := h.bounded b hb
  have hCr0 : 0 ≤ Cr := by
    have hsecond := h.second 0 le_rfl
    have hnon : 0 ≤ ∫ v, r2 v ∂ν 0 := integral_nonneg fun v => r2_nonneg v
    linarith [hCr 0 ⟨le_rfl,hb⟩]
  let B : ℝ := Cgen*(1+Cr)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let F : ℕ → ℝ → ℝ := fun n t => pairing (ν t) (Landau.Velocity.backward (M t) (clip n f))
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n)
      (volume.restrict (Icc 0 b)) := by
    let φ := clip n f
    have hFc : ContinuousOn (fun t => pairing (ν t) φ) (Ici (0:ℝ)) :=
      h.cont φ (clip_smooth n hf).continuous (clip_compact n f)
    have hEq := h.equation φ (clip_smooth n hf) (clip_compact n f)
    have heq (t : ℝ) : F n t = pairing (ν t) (Landau.Velocity.backward (M t) φ) := rfl
    exact hEq.measurable hFc |>.congr (ae_of_all _ fun t => (heq t).symm)
  have hFnBound (n : ℕ) : ∀ t ∈ Icc 0 b, ‖F n t‖ ≤ B := by
    intro t ht
    let hp : IsProbabilityMeasure (ν t) := h.prob t ht.1
    let _ : IsFiniteMeasure (ν t) := probability_finite hp
    have hsecond := h.second t ht.1
    have hfnInt : Integrable (fun v => Landau.Velocity.backward (M t) (clip n f) v) (ν t) :=
      ((smooth_backward (M t) (clip_smooth n hf)).continuous).integrable_of_hasCompactSupport
        (compact_backward (M t) (clip_compact n f))
    have hdom : Integrable (fun v : Point => Cgen*(1+r2 v)) (ν t) := by
      have hconst : Integrable (fun _ : Point => (1:ℝ)) (ν t) := integrable_const _
      simpa [Pi.add_apply,mul_add] using (hconst.add hsecond.total.integrable).const_mul Cgen
    have hpoint : ∀ v, ‖Landau.Velocity.backward (M t) (clip n f) v‖ ≤ Cgen*(1+r2 v) := by
      intro v
      rw [Real.norm_eq_abs]
      exact hCgen (M t) (hM t ht.1) n v
    change ‖∫ v, Landau.Velocity.backward (M t) (clip n f) v ∂ν t‖ ≤ B
    calc
      ‖F n t‖ ≤ ∫ v, ‖Landau.Velocity.backward (M t) (clip n f) v‖ ∂ν t :=
        norm_integral_le_integral_norm (μ := ν t) _
      _ ≤ ∫ v, Cgen*(1+r2 v) ∂ν t := integral_mono_ae hfnInt.norm hdom (ae_of_all _ hpoint)
      _ = Cgen*(1+∫ v, r2 v ∂ν t) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hsecond.total.integrable]
        simp [Measure.real_def]
      _ ≤ B := by dsimp [B]; exact mul_le_mul_of_nonneg_left (by linarith [hCr t ht]) hCgen0
  have hTendsto : Tendsto (fun n => ∫ t in Icc 0 b, F n t) atTop
      (𝓝 (∫ t in Icc 0 b, pairing (ν t) (Landau.Velocity.backward (M t) f))) := by
    apply tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 b))
      (fun _ : ℝ => B)
    · exact hFmeas
    · exact integrableOn_const
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [Real.norm_eq_abs,F] using hFnBound n t ht
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact backward_pairing_clip_tendsto (ν t) (probability_finite (h.prob t ht.1))
        (h.second t ht.1) (M t) f hf
        ⟨Cgen,hCgen0,fun n v => hCgen (M t) (hM t ht.1) n v⟩
  have hbalance (n : ℕ) :
      pairing (ν b) (clip n f) - pairing (ν 0) (clip n f) =
        ∫ t in Icc 0 b, F n t := by
    let φ := clip n f
    have hFc : ContinuousOn (fun t => pairing (ν t) φ) (Ici (0:ℝ)) :=
      h.cont φ (clip_smooth n hf).continuous (clip_compact n f)
    have hEq := h.equation φ (clip_smooth n hf) (clip_compact n f)
    have hGint : IntegrableOn (fun t => pairing (ν t) (Landau.Velocity.backward (M t) φ)) (Icc 0 b) := by
      apply hEq.integrable_bound hFc
      intro t ht
      simpa [F,φ,Real.norm_eq_abs] using hFnBound n t ht
    simpa [F,φ] using hEq.balance_zero hFc hb hGint
  have hEndB := pairing_clip_tendsto (ν b) (probability_finite (h.prob b hb)) f hf hvalue
  have hEnd0 := pairing_clip_tendsto (ν 0) (probability_finite (h.prob 0 le_rfl)) f hf hvalue
  have hEnds : Tendsto (fun n => pairing (ν b) (clip n f)-pairing (ν 0) (clip n f))
      atTop (𝓝 (pairing (ν b) f-pairing (ν 0) f)) := hEndB.sub hEnd0
  have hInts : Tendsto (fun n => ∫ t in Icc 0 b, F n t) atTop
      (𝓝 (∫ t in Icc 0 b, pairing (ν t) (Landau.Velocity.backward (M t) f))) := hTendsto
  have hEqLimit : Tendsto (fun n => pairing (ν b) (clip n f)-pairing (ν 0) (clip n f))
      atTop (𝓝 (∫ t in Icc 0 b, pairing (ν t) (Landau.Velocity.backward (M t) f))) :=
    hInts.congr' (Eventually.of_forall fun n => (hbalance n).symm)
  exact tendsto_nhds_unique hEnds hEqLimit

end TriLaw
end
end Landau.Sharp
