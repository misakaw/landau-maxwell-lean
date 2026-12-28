module
public import Sharp.AngleLaw28Weak
public import Landau.ClipBound
public import Landau.TimeZero
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace AngleLaw28
variable {M : ℝ → Space 2} {ν : Curve 2}

theorem cosine_clip_generator_bound_uniform (k : Space 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Space 2), Allowed M → ∀ (n : ℕ) (v : Space 2),
      |backward M (clip n (cosineWave k)) v| ≤ C*(1+r2 v) := by
  obtain ⟨Ccut,hCcut⟩ := D_cut_bound (d:=2)
  obtain ⟨Cmult,hCmult⟩ := multiplier_bound 2
  have hMunit : Allowed (fun _ : Fin 2 => (1:ℝ)) := by
    constructor
    · intro i; norm_num
    · simp
  have hCcut0 : 0 ≤ Ccut :=
    (abs_nonneg (D 0 (cut 0) 0)).trans (hCcut 0 0 0)
  have hCmult0 : 0 ≤ Cmult :=
    (abs_nonneg (multiplier (fun _ : Fin 2 => (1:ℝ)) 0 0)).trans
      (hCmult _ hMunit.nonneg hMunit.trace 0 0)
  let K : ℝ := k 0^2+k 1^2
  let S : ℝ := |k 0|+|k 1|
  let A : ℝ := 2+3*K
  let B : ℝ := Cmult+4*Ccut*S
  let C : ℝ := A+B
  have hC0 : 0 ≤ C := by dsimp [C,A,B,K,S]; positivity
  refine ⟨C,hC0,?_⟩
  intro M hM n v
  have hwave : ContDiff ℝ ∞ (cosineWave k) := by
    unfold cosineWave phase
    fun_prop
  have hcut0v : 0 ≤ cut n v := by unfold cut; exact bump.nonneg
  have hcut1v : cut n v ≤ 1 := by unfold cut; exact bump.le_one
  have hback : |backward M (cosineWave k) v| ≤ A*(1+r2 v) := by
    simpa [A,K] using cosine_generator_bound M k hM v
  have hA0 : 0 ≤ A := by dsimp [A,K]; positivity
  have hr2 : 0 ≤ r2 v := r2_nonneg v
  have hfactor0 : 0 ≤ A*(1+r2 v) :=
    mul_nonneg hA0 (by linarith [r2_nonneg v])
  have hD (i : Fin 2) : |D i (cosineWave k) v| ≤ S := by
    change |D i (fun w => Real.cos (phase k w)) v| ≤ _
    rw [D_cos_phase,abs_mul,abs_neg]
    have hk : |k i| ≤ S := by
      dsimp [S]
      fin_cases i <;> simp
    calc
      abs (Real.sin (phase k v))*abs (k i) ≤ 1*abs (k i) :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |k i| := by ring
      _ ≤ S := hk
  have hcross : |∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| ≤
      2*Ccut*S := by
    have hcomb := hM.combination (C:=Ccut*S) (fun i => by
      calc
        ‖D i (cut n) v*D i (cosineWave k) v‖ =
            abs (D i (cut n) v)*abs (D i (cosineWave k) v) := by
              simp only [norm_mul,Real.norm_eq_abs]
        _ ≤ Ccut*S := by
          calc
            abs (D i (cut n) v)*abs (D i (cosineWave k) v) ≤
                Ccut*abs (D i (cosineWave k) v) :=
              mul_le_mul_of_nonneg_right (hCcut i n v) (abs_nonneg _)
            _ ≤ Ccut*S := mul_le_mul_of_nonneg_left (hD i) hCcut0)
    calc
      |∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| ≤
          (2:ℝ)*(Ccut*S) := by simpa [Real.norm_eq_abs] using hcomb
      _ = 2*Ccut*S := by ring
  have hmult : |multiplier M n v*cosineWave k v| ≤ Cmult := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (hCmult M hM.nonneg hM.trace n v)
  have hcross' : |2*∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| ≤ 4*Ccut*S := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    nlinarith [hcross]
  have hcutterm : |cut n v*backward M (cosineWave k) v| ≤ A*(1+r2 v) := by
    rw [abs_mul,abs_of_nonneg hcut0v]
    calc
      cut n v*|backward M (cosineWave k) v| ≤ cut n v*(A*(1+r2 v)) :=
        mul_le_mul_of_nonneg_left hback hcut0v
      _ ≤ 1*(A*(1+r2 v)) :=
        mul_le_mul_of_nonneg_right hcut1v hfactor0
      _ = A*(1+r2 v) := by ring
  have hformula := backward_clip (M:=M) (n:=n) (x:=v) (f:=cosineWave k) hwave
  have hsum :
      |cut n v*backward M (cosineWave k) v + multiplier M n v*cosineWave k v +
        2*∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| ≤ A*(1+r2 v)+B := by
    have htri1 := abs_add_le
      (cut n v*backward M (cosineWave k) v) (multiplier M n v*cosineWave k v)
    have htri2 := abs_add_le
      (cut n v*backward M (cosineWave k) v + multiplier M n v*cosineWave k v)
      (2*∑ i, M i*(D i (cut n) v*D i (cosineWave k) v))
    dsimp [B]
    nlinarith [htri1,htri2,hcutterm,hmult,hcross']
  have hB : 0 ≤ B := by dsimp [B,S]; positivity
  rw [hformula]
  change |cut n v*backward M (cosineWave k) v + multiplier M n v*cosineWave k v +
    2*∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| ≤ C*(1+r2 v)
  dsimp [C,A,B]
  nlinarith [hsum,hB,hr2]

private theorem probability_finite {μ : Measure (Space 2)}
    (hp : IsProbabilityMeasure μ) : IsFiniteMeasure μ := by
  constructor
  rw [hp.measure_univ]
  exact ENNReal.one_lt_top

theorem cosine_backward_pairing_tendsto
    (μ : Measure (Space 2)) (hm : IsFiniteMeasure μ) (hm2 : SecondMoments μ)
    (M : Space 2) (hM : Allowed M) (k : Space 2) :
    Tendsto (fun n => pairing μ (backward M (clip n (cosineWave k)))) atTop
      (𝓝 (pairing μ (backward M (cosineWave k)))) := by
  let : IsFiniteMeasure μ := hm
  obtain ⟨C,hC0,hC⟩ := cosine_clip_generator_bound M k hM
  let B : Space 2 → ℝ := fun v => C*(1+r2 v)
  have hB : Integrable B μ := by
    have h1 : Integrable (fun _ : Space 2 => (1:ℝ)) μ := integrable_const _
    simpa [B,Pi.add_apply,mul_add] using (h1.add hm2.total.integrable).const_mul C
  have hFn : ∀ n, AEStronglyMeasurable
      (fun v => backward M (clip n (cosineWave k)) v) μ := by
    intro n
    exact (smooth_backward M (clip_smooth n (by
      unfold cosineWave phase
      fun_prop))).continuous.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ v ∂μ,
      ‖backward M (clip n (cosineWave k)) v‖ ≤ B v := by
    intro n
    filter_upwards [] with v
    rw [Real.norm_eq_abs]
    exact hC n v
  have hpoint (v : Space 2) : Tendsto
      (fun n => backward M (clip n (cosineWave k)) v) atTop
        (𝓝 (backward M (cosineWave k) v)) := by
    have hwave : ContDiff ℝ ∞ (cosineWave k) := by
      unfold cosineWave phase
      fun_prop
    have hc (i : Fin 2) : Tendsto
        (fun n => M i*(D i (cut n) v*D i (cosineWave k) v)) atTop (𝓝 0) := by
      simpa using ((D_cut_limit i v).mul_const (D i (cosineWave k) v)).const_mul (M i)
    have hcross : Tendsto (fun n => clipCross M n (cosineWave k) v) atTop (𝓝 0) := by
      simpa [clipCross] using tendsto_finsetSum Finset.univ (fun i _ => hc i)
    have hlim := (((cut_limit v).mul_const (backward M (cosineWave k) v)).add
      ((multiplier_limit v M).mul_const (cosineWave k v))).add (hcross.const_mul 2)
    have hrewrite : (fun n => backward M (clip n (cosineWave k)) v) =
        (fun n => cut n v*backward M (cosineWave k) v +
          multiplier M n v*cosineWave k v + 2*clipCross M n (cosineWave k) v) := by
      funext n
      exact backward_clip M n v hwave
    rw [hrewrite]
    simpa using hlim
  have hlim : ∀ᵐ v ∂μ, Tendsto
      (fun n => backward M (clip n (cosineWave k)) v) atTop
        (𝓝 (backward M (cosineWave k) v)) := ae_of_all _ hpoint
  change Tendsto (fun n => ∫ v, backward M (clip n (cosineWave k)) v ∂μ) atTop
    (𝓝 (∫ v, backward M (cosineWave k) v ∂μ))
  exact tendsto_integral_of_dominated_convergence B hFn hB hbound hlim

theorem cosine_pairing_clip_tendsto
    (μ : Measure (Space 2)) (hm : IsFiniteMeasure μ) (k : Space 2) :
    Tendsto (fun n => pairing μ (clip n (cosineWave k))) atTop
      (𝓝 (pairing μ (cosineWave k))) := by
  let : IsFiniteMeasure μ := hm
  have hwave : ContDiff ℝ ∞ (cosineWave k) := by
    unfold cosineWave phase
    fun_prop
  have hFn : ∀ n, AEStronglyMeasurable (clip n (cosineWave k)) μ := by
    intro n
    exact (clip_smooth n hwave).continuous.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ v ∂μ, ‖clip n (cosineWave k) v‖ ≤ (1:ℝ) := by
    intro n
    filter_upwards [] with v
    rw [Real.norm_eq_abs,clip,abs_mul,abs_of_nonneg (by unfold cut; exact bump.nonneg)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by unfold cut; exact bump.le_one)).trans
      (Real.abs_cos_le_one _)
  have hlim : ∀ᵐ v ∂μ, Tendsto (fun n => clip n (cosineWave k) v) atTop
      (𝓝 (cosineWave k v)) := by
    filter_upwards [] with v
    change Tendsto (fun n => cut n v*cosineWave k v) atTop (𝓝 (cosineWave k v))
    simpa using (cut_limit v).mul_const (cosineWave k v)
  change Tendsto (fun n => ∫ v, clip n (cosineWave k) v ∂μ) atTop
    (𝓝 (∫ v, cosineWave k v ∂μ))
  exact tendsto_integral_of_dominated_convergence (fun _ : Space 2 => (1:ℝ))
    hFn (integrable_const 1) hbound hlim

theorem cosine_balance
    (h : LinearLaw M ν) (hM : ∀ t, 0 ≤ t → Allowed (M t))
    (k : Space 2) {b : ℝ} (hb : 0 ≤ b) :
    pairing (ν b) (cosineWave k) - pairing (ν 0) (cosineWave k) =
      ∫ t in Icc 0 b, pairing (ν t) (backward (M t) (cosineWave k)) := by
  have hWave : ContDiff ℝ ∞ (cosineWave k) := by
    unfold cosineWave phase
    fun_prop
  obtain ⟨Cgen,hCgen0,hCgen⟩ := cosine_clip_generator_bound_uniform k
  obtain ⟨Cr,hCr⟩ := h.bounded b hb
  have hCr0 : 0 ≤ Cr := by
    have hsecond := h.second 0 le_rfl
    have hnon : 0 ≤ ∫ v, r2 v ∂ν 0 := integral_nonneg fun v => r2_nonneg v
    linarith [hCr 0 ⟨le_rfl,hb⟩]
  let B : ℝ := Cgen*(1+Cr)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let F : ℕ → ℝ → ℝ := fun n t =>
    pairing (ν t) (backward (M t) (clip n (cosineWave k)))
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n)
      (volume.restrict (Icc 0 b)) := by
    let φ := clip n (cosineWave k)
    have hFc : ContinuousOn (fun t => pairing (ν t) φ) (Ici (0:ℝ)) := by
      exact h.cont φ (clip_smooth n hWave).continuous
        (clip_compact n (cosineWave k))
    have hEq := h.equation φ (clip_smooth n hWave)
      (clip_compact n (cosineWave k))
    have heq (t : ℝ) : F n t = pairing (ν t) (backward (M t) φ) := rfl
    exact hEq.measurable hFc |>.congr (ae_of_all _ fun t => (heq t).symm)
  have hFnBound (n : ℕ) : ∀ t ∈ Icc 0 b, ‖F n t‖ ≤ B := by
    intro t ht
    let hp : IsProbabilityMeasure (ν t) := h.prob t ht.1
    let : IsFiniteMeasure (ν t) := probability_finite hp
    have hsecond := h.second t ht.1
    have hfnInt : Integrable (fun v => backward (M t) (clip n (cosineWave k)) v) (ν t) :=
      ((smooth_backward (M t) (clip_smooth n hWave)).continuous).integrable_of_hasCompactSupport
        (compact_backward (M t) (clip_compact n (cosineWave k)))
    have hdom : Integrable (fun v : Space 2 => Cgen*(1+r2 v)) (ν t) := by
      have hconst : Integrable (fun _ : Space 2 => (1:ℝ)) (ν t) := integrable_const _
      simpa [Pi.add_apply,mul_add] using (hconst.add hsecond.total.integrable).const_mul Cgen
    have hpoint : ∀ v, ‖backward (M t) (clip n (cosineWave k)) v‖ ≤ Cgen*(1+r2 v) := by
      intro v
      rw [Real.norm_eq_abs]
      exact hCgen (M t) (hM t ht.1) n v
    change ‖∫ v, backward (M t) (clip n (cosineWave k)) v ∂ν t‖ ≤ B
    have hnorm := norm_integral_le_integral_norm
      (μ := ν t) (fun v => backward (M t) (clip n (cosineWave k)) v)
    calc
      ‖F n t‖ ≤ ∫ v, ‖backward (M t) (clip n (cosineWave k)) v‖ ∂ν t := hnorm
      _ ≤ ∫ v, Cgen*(1+r2 v) ∂ν t := integral_mono_ae hfnInt.norm hdom (ae_of_all _ hpoint)
      _ = Cgen*(1+∫ v, r2 v ∂ν t) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hsecond.total.integrable]
        simp [Measure.real_def]
      _ ≤ B := by
        dsimp [B]
        exact mul_le_mul_of_nonneg_left (by linarith [hCr t ht]) hCgen0
  have hTendsto : Tendsto (fun n => ∫ t in Icc 0 b, F n t) atTop
      (𝓝 (∫ t in Icc 0 b, pairing (ν t) (backward (M t) (cosineWave k)))) := by
    apply tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 b))
      (fun _ : ℝ => B)
    · exact hFmeas
    · exact integrableOn_const
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [Real.norm_eq_abs,F] using hFnBound n t ht
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact cosine_backward_pairing_tendsto (ν t)
        (probability_finite (h.prob t ht.1)) (h.second t ht.1) (M t)
        (hM t ht.1) k
  have hbalance (n : ℕ) :
      pairing (ν b) (clip n (cosineWave k)) - pairing (ν 0) (clip n (cosineWave k)) =
        ∫ t in Icc 0 b, F n t := by
    let φ := clip n (cosineWave k)
    have hFc : ContinuousOn (fun t => pairing (ν t) φ) (Ici (0:ℝ)) := by
      exact h.cont φ (clip_smooth n hWave).continuous
        (clip_compact n (cosineWave k))
    have hEq := h.equation φ (clip_smooth n hWave)
      (clip_compact n (cosineWave k))
    have hGint : IntegrableOn (fun t => pairing (ν t) (backward (M t) φ)) (Icc 0 b) := by
      apply hEq.integrable_bound hFc
      intro t ht
      simpa [F,φ,Real.norm_eq_abs] using hFnBound n t ht
    simpa [F,φ] using hEq.balance_zero hFc hb hGint
  have hEndB := cosine_pairing_clip_tendsto (ν b)
    (probability_finite (h.prob b hb)) k
  have hEnd0 := cosine_pairing_clip_tendsto (ν 0)
    (probability_finite (h.prob 0 le_rfl)) k
  have hEnds : Tendsto
      (fun n => pairing (ν b) (clip n (cosineWave k)) - pairing (ν 0) (clip n (cosineWave k)))
      atTop (𝓝 (pairing (ν b) (cosineWave k) - pairing (ν 0) (cosineWave k))) :=
    hEndB.sub hEnd0
  have hInts : Tendsto (fun n => ∫ t in Icc 0 b, F n t) atTop
      (𝓝 (∫ t in Icc 0 b, pairing (ν t) (backward (M t) (cosineWave k)))) := hTendsto
  have hEqLimit : Tendsto
      (fun n => pairing (ν b) (clip n (cosineWave k)) - pairing (ν 0) (clip n (cosineWave k)))
      atTop (𝓝 (∫ t in Icc 0 b, pairing (ν t) (backward (M t) (cosineWave k)))) :=
    hInts.congr' (Eventually.of_forall fun n => (hbalance n).symm)
  exact tendsto_nhds_unique hEnds hEqLimit

theorem smooth_wave_clip_generator_bound_uniform
    (f : Space 2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (A S : ℝ) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hvalue : ∀ v, |f v| ≤ 1)
    (hback : ∀ M : Space 2, Allowed M → ∀ v,
      |backward M f v| ≤ A*(1+r2 v))
    (hD : ∀ i v, |D i f v| ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Space 2), Allowed M → ∀ (n : ℕ) (v : Space 2),
      |backward M (clip n f) v| ≤ C*(1+r2 v) := by
  obtain ⟨Ccut,hCcut⟩ := D_cut_bound (d:=2)
  obtain ⟨Cmult,hCmult⟩ := multiplier_bound 2
  have hMunit : Allowed (fun _ : Fin 2 => (1:ℝ)) := by
    constructor
    · intro i; norm_num
    · simp
  have hCcut0 : 0 ≤ Ccut := (abs_nonneg (D 0 (cut 0) 0)).trans (hCcut 0 0 0)
  have hCmult0 : 0 ≤ Cmult :=
    (abs_nonneg (multiplier (fun _ : Fin 2 => (1:ℝ)) 0 0)).trans
      (hCmult _ hMunit.nonneg hMunit.trace 0 0)
  let B : ℝ := Cmult+4*Ccut*S
  let C : ℝ := A+B
  have hC0 : 0 ≤ C := by dsimp [C,B]; positivity
  refine ⟨C,hC0,?_⟩
  intro M hM n v
  have hcut0v : 0 ≤ cut n v := by unfold cut; exact bump.nonneg
  have hcut1v : cut n v ≤ 1 := by unfold cut; exact bump.le_one
  have hfactor0 : 0 ≤ A*(1+r2 v) :=
    mul_nonneg hA (by linarith [r2_nonneg v])
  have hcross : |∑ i, M i*(D i (cut n) v*D i f v)| ≤ 2*Ccut*S := by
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
      |∑ i, M i*(D i (cut n) v*D i f v)| ≤ (2:ℝ)*(Ccut*S) := by
        simpa [Real.norm_eq_abs] using hcomb
      _ = 2*Ccut*S := by ring
  have hmult' : |multiplier M n v*f v| ≤ Cmult := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hvalue v)).trans
      (hCmult M hM.nonneg hM.trace n v)
  have hcross' : |2*∑ i, M i*(D i (cut n) v*D i f v)| ≤ 4*Ccut*S := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    nlinarith [hcross]
  have hcutterm : |cut n v*backward M f v| ≤ A*(1+r2 v) := by
    rw [abs_mul,abs_of_nonneg hcut0v]
    calc
      cut n v*|backward M f v| ≤ cut n v*(A*(1+r2 v)) :=
        mul_le_mul_of_nonneg_left (hback M hM v) hcut0v
      _ ≤ 1*(A*(1+r2 v)) := mul_le_mul_of_nonneg_right hcut1v hfactor0
      _ = A*(1+r2 v) := by ring
  have hsum : |cut n v*backward M f v + multiplier M n v*f v +
      2*∑ i, M i*(D i (cut n) v*D i f v)| ≤ A*(1+r2 v)+B := by
    have htri1 := abs_add_le (cut n v*backward M f v) (multiplier M n v*f v)
    have htri2 := abs_add_le (cut n v*backward M f v+multiplier M n v*f v)
      (2*∑ i, M i*(D i (cut n) v*D i f v))
    dsimp [B]
    nlinarith [htri1,htri2,hcutterm,hmult',hcross']
  have hformula := backward_clip (M:=M) (n:=n) (x:=v) (f:=f) hf
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr2 : 0 ≤ r2 v := r2_nonneg v
  rw [hformula]
  change |cut n v*backward M f v+multiplier M n v*f v+
    2*∑ i, M i*(D i (cut n) v*D i f v)| ≤ C*(1+r2 v)
  dsimp [C,B]
  nlinarith [hsum,hB,hr2]

theorem smooth_wave_pairing_clip_tendsto
    (μ : Measure (Space 2)) (hm : IsFiniteMeasure μ) (f : Space 2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hvalue : ∀ v, |f v| ≤ 1) :
    Tendsto (fun n => pairing μ (clip n f)) atTop (𝓝 (pairing μ f)) := by
  let : IsFiniteMeasure μ := hm
  have hFn : ∀ n, AEStronglyMeasurable (clip n f) μ := by
    intro n
    exact (clip_smooth n hf).continuous.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ v ∂μ, ‖clip n f v‖ ≤ (1:ℝ) := by
    intro n
    filter_upwards [] with v
    rw [Real.norm_eq_abs,clip,abs_mul,abs_of_nonneg (by unfold cut; exact bump.nonneg)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by unfold cut; exact bump.le_one)).trans
      (hvalue v)
  have hlim : ∀ᵐ v ∂μ, Tendsto (fun n => clip n f v) atTop (𝓝 (f v)) := by
    filter_upwards [] with v
    change Tendsto (fun n => cut n v*f v) atTop (𝓝 (f v))
    simpa using (cut_limit v).mul_const (f v)
  change Tendsto (fun n => ∫ v, clip n f v ∂μ) atTop (𝓝 (∫ v, f v ∂μ))
  exact tendsto_integral_of_dominated_convergence (fun _ : Space 2 => (1:ℝ))
    hFn (integrable_const 1) hbound hlim

theorem smooth_wave_backward_pairing_tendsto
    (μ : Measure (Space 2)) (hm : IsFiniteMeasure μ) (hm2 : SecondMoments μ)
    (M : Space 2) (f : Space 2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hclip : ∃ C : ℝ, 0 ≤ C ∧ ∀ n v,
      |backward M (clip n f) v| ≤ C*(1+r2 v)) :
    Tendsto (fun n => pairing μ (backward M (clip n f))) atTop
      (𝓝 (pairing μ (backward M f))) := by
  let : IsFiniteMeasure μ := hm
  obtain ⟨C,hC0,hC⟩ := hclip
  let B : Space 2 → ℝ := fun v => C*(1+r2 v)
  have hB : Integrable B μ := by
    have h1 : Integrable (fun _ : Space 2 => (1:ℝ)) μ := integrable_const _
    simpa [B,Pi.add_apply,mul_add] using (h1.add hm2.total.integrable).const_mul C
  have hFn : ∀ n, AEStronglyMeasurable
      (fun v => backward M (clip n f) v) μ := by
    intro n
    exact (smooth_backward M (clip_smooth n hf)).continuous.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ v ∂μ,
      ‖backward M (clip n f) v‖ ≤ B v := by
    intro n
    filter_upwards [] with v
    rw [Real.norm_eq_abs]
    exact hC n v
  have hpoint (v : Space 2) : Tendsto (fun n => backward M (clip n f) v) atTop
      (𝓝 (backward M f v)) := by
    have hc (i : Fin 2) : Tendsto
        (fun n => M i*(D i (cut n) v*D i f v)) atTop (𝓝 0) := by
      simpa using ((D_cut_limit i v).mul_const (D i f v)).const_mul (M i)
    have hcross : Tendsto (fun n => clipCross M n f v) atTop (𝓝 0) := by
      simpa [clipCross] using tendsto_finsetSum Finset.univ (fun i _ => hc i)
    have hlim := (((cut_limit v).mul_const (backward M f v)).add
      ((multiplier_limit v M).mul_const (f v))).add (hcross.const_mul 2)
    have hrewrite : (fun n => backward M (clip n f) v) =
        (fun n => cut n v*backward M f v+multiplier M n v*f v+2*clipCross M n f v) := by
      funext n
      exact backward_clip M n v hf
    rw [hrewrite]
    simpa using hlim
  have hlim : ∀ᵐ v ∂μ, Tendsto (fun n => backward M (clip n f) v) atTop
      (𝓝 (backward M f v)) := ae_of_all _ hpoint
  change Tendsto (fun n => ∫ v, backward M (clip n f) v ∂μ) atTop
    (𝓝 (∫ v, backward M f v ∂μ))
  exact tendsto_integral_of_dominated_convergence B hFn hB hbound hlim

theorem smooth_wave_balance
    (h : LinearLaw M ν) (hM : ∀ t, 0 ≤ t → Allowed (M t))
    (f : Space 2 → ℝ) (hf : ContDiff ℝ ∞ f) (hvalue : ∀ v, |f v| ≤ 1)
    (hclip : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Space 2, Allowed M → ∀ n v,
      |backward M (clip n f) v| ≤ C*(1+r2 v))
    {b : ℝ} (hb : 0 ≤ b) :
    pairing (ν b) f - pairing (ν 0) f =
      ∫ t in Icc 0 b, pairing (ν t) (backward (M t) f) := by
  obtain ⟨Cgen,hCgen0,hCgen⟩ := hclip
  obtain ⟨Cr,hCr⟩ := h.bounded b hb
  have hCr0 : 0 ≤ Cr := by
    have hsecond := h.second 0 le_rfl
    have hnon : 0 ≤ ∫ v, r2 v ∂ν 0 := integral_nonneg fun v => r2_nonneg v
    linarith [hCr 0 ⟨le_rfl,hb⟩]
  let B : ℝ := Cgen*(1+Cr)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let F : ℕ → ℝ → ℝ := fun n t => pairing (ν t) (backward (M t) (clip n f))
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n)
      (volume.restrict (Icc 0 b)) := by
    let φ := clip n f
    have hFc : ContinuousOn (fun t => pairing (ν t) φ) (Ici (0:ℝ)) :=
      h.cont φ (clip_smooth n hf).continuous (clip_compact n f)
    have hEq := h.equation φ (clip_smooth n hf) (clip_compact n f)
    have heq (t : ℝ) : F n t = pairing (ν t) (backward (M t) φ) := rfl
    exact hEq.measurable hFc |>.congr (ae_of_all _ fun t => (heq t).symm)
  have hFnBound (n : ℕ) : ∀ t ∈ Icc 0 b, ‖F n t‖ ≤ B := by
    intro t ht
    let hp : IsProbabilityMeasure (ν t) := h.prob t ht.1
    let : IsFiniteMeasure (ν t) := probability_finite hp
    have hsecond := h.second t ht.1
    have hfnInt : Integrable (fun v => backward (M t) (clip n f) v) (ν t) :=
      ((smooth_backward (M t) (clip_smooth n hf)).continuous).integrable_of_hasCompactSupport
        (compact_backward (M t) (clip_compact n f))
    have hdom : Integrable (fun v : Space 2 => Cgen*(1+r2 v)) (ν t) := by
      have hconst : Integrable (fun _ : Space 2 => (1:ℝ)) (ν t) := integrable_const _
      simpa [Pi.add_apply,mul_add] using (hconst.add hsecond.total.integrable).const_mul Cgen
    have hpoint : ∀ v, ‖backward (M t) (clip n f) v‖ ≤ Cgen*(1+r2 v) := by
      intro v
      rw [Real.norm_eq_abs]
      exact hCgen (M t) (hM t ht.1) n v
    change ‖∫ v, backward (M t) (clip n f) v ∂ν t‖ ≤ B
    calc
      ‖F n t‖ ≤ ∫ v, ‖backward (M t) (clip n f) v‖ ∂ν t :=
        norm_integral_le_integral_norm (μ := ν t) _
      _ ≤ ∫ v, Cgen*(1+r2 v) ∂ν t := integral_mono_ae hfnInt.norm hdom (ae_of_all _ hpoint)
      _ = Cgen*(1+∫ v, r2 v ∂ν t) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hsecond.total.integrable]
        simp [Measure.real_def]
      _ ≤ B := by dsimp [B]; exact mul_le_mul_of_nonneg_left (by linarith [hCr t ht]) hCgen0
  have hTendsto : Tendsto (fun n => ∫ t in Icc 0 b, F n t) atTop
      (𝓝 (∫ t in Icc 0 b, pairing (ν t) (backward (M t) f))) := by
    apply tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 b))
      (fun _ : ℝ => B)
    · exact hFmeas
    · exact integrableOn_const
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [Real.norm_eq_abs,F] using hFnBound n t ht
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact smooth_wave_backward_pairing_tendsto (ν t)
        (probability_finite (h.prob t ht.1)) (h.second t ht.1) (M t)
        f hf ⟨Cgen,hCgen0,fun n v => hCgen (M t) (hM t ht.1) n v⟩
  have hbalance (n : ℕ) :
      pairing (ν b) (clip n f) - pairing (ν 0) (clip n f) =
        ∫ t in Icc 0 b, F n t := by
    let φ := clip n f
    have hFc : ContinuousOn (fun t => pairing (ν t) φ) (Ici (0:ℝ)) :=
      h.cont φ (clip_smooth n hf).continuous (clip_compact n f)
    have hEq := h.equation φ (clip_smooth n hf) (clip_compact n f)
    have hGint : IntegrableOn (fun t => pairing (ν t) (backward (M t) φ)) (Icc 0 b) := by
      apply hEq.integrable_bound hFc
      intro t ht
      simpa [F,φ,Real.norm_eq_abs] using hFnBound n t ht
    simpa [F,φ] using hEq.balance_zero hFc hb hGint
  have hEndB := smooth_wave_pairing_clip_tendsto (ν b)
    (probability_finite (h.prob b hb)) f hf hvalue
  have hEnd0 := smooth_wave_pairing_clip_tendsto (ν 0)
    (probability_finite (h.prob 0 le_rfl)) f hf hvalue
  have hEnds : Tendsto (fun n => pairing (ν b) (clip n f)-pairing (ν 0) (clip n f))
      atTop (𝓝 (pairing (ν b) f-pairing (ν 0) f)) := hEndB.sub hEnd0
  have hInts : Tendsto (fun n => ∫ t in Icc 0 b, F n t) atTop
      (𝓝 (∫ t in Icc 0 b, pairing (ν t) (backward (M t) f))) := hTendsto
  have hEqLimit : Tendsto (fun n => pairing (ν b) (clip n f)-pairing (ν 0) (clip n f))
      atTop (𝓝 (∫ t in Icc 0 b, pairing (ν t) (backward (M t) f))) :=
    hInts.congr' (Eventually.of_forall fun n => (hbalance n).symm)
  exact tendsto_nhds_unique hEnds hEqLimit

def sineWave (k : Space 2) : Space 2 → ℝ := fun v => Real.sin (phase k v)

theorem sine_generator_bound (M k : Space 2) (hM : Allowed M) (v : Space 2) :
    |backward M (sineWave k) v| ≤
      (2+3*(k 0^2+k 1^2))*(1+r2 v) := by
  let K : ℝ := k 0^2+k 1^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr2 : 0 ≤ r2 v := r2_nonneg v
  have hphase := phase_sq_bound k v
  have hrot := phase_sq_bound (rotateFreq k) v
  have hrotK : (rotateFreq k 0)^2+(rotateFreq k 1)^2 = K := by
    simp [rotateFreq,K]
    ring
  have hrot' : (phase (rotateFreq k) v)^2 ≤ K*r2 v := by
    simpa only [hrotK] using hrot
  have hphaseAbs : |phase k v| ≤ 1+K*r2 v := by
    have hx2 : |phase k v|^2 ≤ K*r2 v := by simpa [sq_abs] using hphase
    nlinarith [sq_nonneg (|phase k v|-(1+K*r2 v))]
  have hpot0 : 0 ≤ ∑ i, M i*(k i)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hM.nonneg i) (sq_nonneg _)
  have hki (i : Fin 2) : (k i)^2 ≤ K := by
    fin_cases i <;> dsimp [K] <;> nlinarith [sq_nonneg (k 0),sq_nonneg (k 1)]
  have hpot : ∑ i, M i*(k i)^2 ≤ 2*K := by
    calc
      ∑ i, M i*(k i)^2 ≤ ∑ i, M i*K :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hki i) (hM.nonneg i)
      _ = 2*K := by rw [← Finset.sum_mul,hM.trace]; norm_num
  have hc : |Real.cos (phase k v)| ≤ 1 := Real.abs_cos_le_one _
  have hs : |Real.sin (phase k v)| ≤ 1 := Real.abs_sin_le_one _
  have hfirst : |-(phase (rotateFreq k) v)^2*Real.sin (phase k v)| ≤ K*r2 v := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    calc
      (phase (rotateFreq k) v)^2*|Real.sin (phase k v)| ≤
          (phase (rotateFreq k) v)^2 :=
        by simpa using (mul_le_mul_of_nonneg_left hs
          (sq_nonneg (phase (rotateFreq k) v)))
      _ ≤ K*r2 v := hrot'
  have hsecond : |2*phase k v*Real.cos (phase k v)| ≤ 2*(1+K*r2 v) := by
    calc
      abs (2*phase k v*Real.cos (phase k v)) =
          2*abs (phase k v)*abs (Real.cos (phase k v)) := by
        rw [abs_mul,abs_mul]; norm_num
      _ ≤ 2*abs (phase k v) := by
        have hprod : abs (phase k v)*abs (Real.cos (phase k v)) ≤ abs (phase k v) := by
          have hn := mul_nonneg (abs_nonneg (phase k v)) (sub_nonneg.mpr hc)
          nlinarith
        nlinarith [hprod]
      _ ≤ 2*(1+K*r2 v) := by nlinarith [hphaseAbs]
  have hthird : |(∑ i, M i*(k i)^2)*Real.sin (phase k v)| ≤ 2*K := by
    rw [abs_mul,abs_of_nonneg hpot0]
    calc
      (∑ i, M i*(k i)^2)*|Real.sin (phase k v)| ≤ ∑ i, M i*(k i)^2 := by
        simpa using mul_le_mul_of_nonneg_left hs hpot0
      _ ≤ 2*K := hpot
  have hsum : |-(phase (rotateFreq k) v)^2*Real.sin (phase k v) -
      2*phase k v*Real.cos (phase k v) -
      (∑ i, M i*(k i)^2)*Real.sin (phase k v)| ≤
        K*r2 v+2*(1+K*r2 v)+2*K := by
    let X := -(phase (rotateFreq k) v)^2*Real.sin (phase k v)
    let Y := 2*phase k v*Real.cos (phase k v)
    let Z := (∑ i, M i*(k i)^2)*Real.sin (phase k v)
    have htri1 : |X-Y| ≤ |X|+|Y| := by
      have h := abs_add_le X (-Y)
      simpa [sub_eq_add_neg,abs_neg] using h
    have htri2 : |X-Y-Z| ≤ |X-Y|+|Z| := by
      simpa [sub_eq_add_neg,abs_neg] using (abs_sub_le (X-Y) 0 Z)
    change |X-Y-Z| ≤ K*r2 v+2*(1+K*r2 v)+2*K
    have hfirst' : |X| ≤ K*r2 v := hfirst
    have hsecond' : |Y| ≤ 2*(1+K*r2 v) := hsecond
    have hthird' : |Z| ≤ 2*K := by simpa [Z] using hthird
    nlinarith [htri1,htri2,hfirst',hsecond',hthird']
  have hfinal : K*r2 v+2*(1+K*r2 v)+2*K ≤ (2+3*K)*(1+r2 v) := by
    nlinarith [hr2,hK]
  change |backward M (fun w => Real.sin (phase k w)) v| ≤ _
  rw [backward_sin_wave]
  have hKdef : K = k 0^2+k 1^2 := rfl
  simpa [K] using hsum.trans hfinal

theorem sine_balance
    (h : LinearLaw M ν) (hM : ∀ t, 0 ≤ t → Allowed (M t))
    (k : Space 2) {b : ℝ} (hb : 0 ≤ b) :
    pairing (ν b) (sineWave k) - pairing (ν 0) (sineWave k) =
      ∫ t in Icc 0 b, pairing (ν t) (backward (M t) (sineWave k)) := by
  have hf : ContDiff ℝ ∞ (sineWave k) := by
    unfold sineWave phase
    fun_prop
  have hvalue (v : Space 2) : |sineWave k v| ≤ 1 := Real.abs_sin_le_one _
  let A : ℝ := 2+3*(k 0^2+k 1^2)
  let S : ℝ := |k 0|+|k 1|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hback (N : Space 2) (hN : Allowed N) (v : Space 2) :
      |backward N (sineWave k) v| ≤ A*(1+r2 v) := by
    simpa [A] using sine_generator_bound N k hN v
  have hD (i : Fin 2) (v : Space 2) : |D i (sineWave k) v| ≤ S := by
    change |D i (fun w => Real.sin (phase k w)) v| ≤ _
    rw [D_sin_phase,abs_mul]
    have hk : |k i| ≤ S := by
      dsimp [S]
      fin_cases i <;> simp
    calc
      abs (Real.cos (phase k v))*abs (k i) ≤ 1*abs (k i) :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |k i| := by ring
      _ ≤ S := hk
  have hclip := smooth_wave_clip_generator_bound_uniform
    (sineWave k) hf A S hA hS hvalue hback hD
  exact smooth_wave_balance h hM (sineWave k) hf hvalue hclip hb

end AngleLaw28
end
end Landau.Sharp
