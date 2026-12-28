module
public import Sharp.AngleLaw28Noncentral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

namespace HighLaw28
open Landau.Dynamics Landau.Velocity.Atom

variable {d : ℕ}

/-- The physical tagged law in any admissible dimension is a genuine linear
weak solution with its prescribed time-dependent Maxwell coefficients. -/
theorem tagLaw_linear (hd : 2 ≤ d) [NeZero d] (μ : Measure (Space d)) (z : Space d)
    (hμ : Standard μ) : LinearLaw (prescribed μ) (tagLaw μ z 1) := by
  change LinearLaw (prescribed μ) ((Landau.Velocity.Walk.physical μ).curve
    (Measure.dirac z) 1)
  exact (Landau.Velocity.Walk.physical_affine μ).controlled.linearLaw
    (Landau.Velocity.Walk.dirac_second z) one_pos hd
    (fun _ ht _ hφ => Landau.Velocity.Walk.maxwell_op hd _
      (hμ.prescribed_allowed hd ht) hφ)

/-- The physical tag's quadratic moment is continuous in time in every
admissible dimension. -/
theorem tagLaw_secondMoment_continuous (hd : 2 ≤ d) [NeZero d]
    (μ : Measure (Space d)) (z : Space d)
    (hμ : Standard μ) :
    ContinuousOn (fun t => ∫ x, r2 x ∂tagLaw μ z 1 t) (Ici (0:ℝ)) := by
  have h := tagLaw_linear hd μ z hμ
  exact LinearMoments.moment_continuous HighMoments.r2_polynomialMoment h (by omega)
    (fun i t ht => LinearMoments.prescribed_abs_le_two
      (ν := fun _ : ℝ => μ) hμ (by omega) i ht)

def cutEnvelope (n : ℕ) (x : Space d) : ℝ := cut n x * (1 + r2 x)

def tailEnvelope (n : ℕ) (x : Space d) : ℝ := (1-cut n x) * (1+r2 x)

def tailPairing (ν : Curve d) (t : ℝ) (n : ℕ) : ℝ :=
  pairing (ν t) (tailEnvelope n)

def complexPairing (ν : Curve d) (t : ℝ) (f : Space d → ℂ) : ℂ :=
  ∫ x, f x ∂ν t

private theorem probability_finite {μ : Measure (Space d)}
    (hp : IsProbabilityMeasure μ) : IsFiniteMeasure μ := by
  constructor
  rw [hp.measure_univ]
  exact ENNReal.one_lt_top

private theorem base_integral (μ : Measure (Space d)) (hm : IsProbabilityMeasure μ)
    (h2 : SecondMoments μ) :
    ∫ x, (1+r2 x) ∂μ = 1 + ∫ x, r2 x ∂μ := by
  letI : IsProbabilityMeasure μ := hm
  letI : IsFiniteMeasure μ := probability_finite hm
  rw [integral_add (integrable_const 1) h2.total.integrable]
  simp [Measure.real_def]

/-- The cutoff of the quadratic envelope converges in expectation using only
the second moment. This is the uniform-integrability input for the actual
tagged law; no fourth moment is assumed. -/
theorem cutEnvelope_pairing_tendsto (μ : Measure (Space d))
    (hm : IsProbabilityMeasure μ) (h2 : SecondMoments μ) :
    Tendsto (fun n => pairing μ (cutEnvelope n)) atTop
      (𝓝 (1 + ∫ x, r2 x ∂μ)) := by
  letI : IsProbabilityMeasure μ := hm
  letI : IsFiniteMeasure μ := probability_finite hm
  have hbase : Integrable (fun x : Space d => 1 + r2 x) μ := by
    exact (integrable_const 1).add h2.total.integrable
  have hFn : ∀ n, AEStronglyMeasurable (cutEnvelope n) μ := by
    intro n
    exact ((smooth_cut n).continuous.mul (continuous_const.add smooth_r2.continuous)).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ x ∂μ, ‖cutEnvelope n x‖ ≤ 1 + r2 x := by
    intro n
    filter_upwards [] with x
    rw [cutEnvelope,norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cut n x from bump.nonneg),
      Real.norm_eq_abs,abs_of_nonneg (by linarith [r2_nonneg x])]
    exact mul_le_of_le_one_left (by linarith [r2_nonneg x]) bump.le_one
  have hpoint (x : Space d) : Tendsto (fun n => cutEnvelope n x) atTop
      (𝓝 (1 + r2 x)) := by
    simpa [cutEnvelope] using (cut_limit x).mul_const (1 + r2 x)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => cutEnvelope n x) atTop
      (𝓝 (1 + r2 x)) := ae_of_all _ hpoint
  have h := tendsto_integral_of_dominated_convergence (fun x : Space d => 1+r2 x)
    hFn hbase hbound hlim
  have hsum : ∫ x, (1+r2 x) ∂μ = 1+∫ x, r2 x ∂μ := by
    exact base_integral μ hm h2
  rw [show (fun n => pairing μ (cutEnvelope n)) =
    (fun n => ∫ x, cutEnvelope n x ∂μ) by rfl]
  rw [← hsum]
  exact h

private theorem tailPairing_eq (hd : 2 ≤ d) [NeZero d]
    (μ : Measure (Space d)) (z : Space d)
    (hμ : Standard μ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    tailPairing (tagLaw μ z 1) t n =
      1 + (∫ x, r2 x ∂tagLaw μ z 1 t) -
        pairing (tagLaw μ z 1 t) (cutEnvelope n) := by
  have hlin := tagLaw_linear hd μ z hμ
  let μt := tagLaw μ z 1 t
  have hp : IsProbabilityMeasure μt := hlin.prob t ht
  letI : IsProbabilityMeasure μt := hp
  letI : IsFiniteMeasure μt := probability_finite hp
  have h2 : SecondMoments μt := hlin.second t ht
  have hbase : Integrable (fun x : Space d => 1+r2 x) μt :=
    (integrable_const 1).add h2.total.integrable
  have hcutint : Integrable (cutEnvelope n) μt :=
    (((smooth_cut n).continuous.mul (continuous_const.add smooth_r2.continuous)).integrable_of_hasCompactSupport
      ((cut_compact n).mul_right))
  have htailEq : (fun x : Space d => tailEnvelope n x) =
      (fun x => (1+r2 x)-cutEnvelope n x) := by
    funext x
    simp [tailEnvelope,cutEnvelope]
    ring
  rw [tailPairing,pairing]
  have hsub : ∫ x, tailEnvelope n x ∂μt =
      (∫ x, (1+r2 x) ∂μt) - ∫ x, cutEnvelope n x ∂μt := by
    calc
      ∫ x, tailEnvelope n x ∂μt =
          ∫ x, (1+r2 x)-cutEnvelope n x ∂μt := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [tailEnvelope,cutEnvelope]
        ring
      _ = (∫ x, (1+r2 x) ∂μt) - ∫ x, cutEnvelope n x ∂μt :=
        integral_sub hbase hcutint
  rw [hsub,base_integral μt hp h2]
  rfl

/-- The second-moment tail is continuous in physical time: it is total second
moment minus a compactly supported cutoff moment. -/
theorem tailPairing_continuousOn (hd : 2 ≤ d) [NeZero d]
    (μ : Measure (Space d)) (z : Space d)
    (hμ : Standard μ) (n : ℕ) :
    ContinuousOn (fun t => tailPairing (tagLaw μ z 1) t n) (Ici (0:ℝ)) := by
  have hlin := tagLaw_linear hd μ z hμ
  have hE := tagLaw_secondMoment_continuous hd μ z hμ
  have hcut : ContinuousOn
      (fun t => pairing (tagLaw μ z 1 t) (cutEnvelope n)) (Ici (0:ℝ)) := by
    apply hlin.cont
    · exact ((smooth_cut n).continuous.mul (continuous_const.add smooth_r2.continuous))
    · exact (cut_compact n).mul_right
  have hEq (t : ℝ) (ht : 0 ≤ t) :
      tailPairing (tagLaw μ z 1) t n =
        1 + (∫ x, r2 x ∂tagLaw μ z 1 t) -
          pairing (tagLaw μ z 1 t) (cutEnvelope n) := by
    exact tailPairing_eq hd μ z hμ n ht
  intro t ht
  have hcont' : ContinuousOn
      (fun t : ℝ => 1 + ((∫ x, r2 x ∂tagLaw μ z 1 t) -
        pairing (tagLaw μ z 1 t) (cutEnvelope n))) (Ici (0:ℝ)) :=
    (continuousOn_const (c := (1:ℝ))).add (hE.sub hcut)
  have hcont : ContinuousOn
      (fun t : ℝ => 1 + (∫ x, r2 x ∂tagLaw μ z 1 t) -
        pairing (tagLaw μ z 1 t) (cutEnvelope n)) (Ici (0:ℝ)) := by
    convert hcont' using 1
    funext t
    ring
  exact (hcont.congr (fun x hx => hEq x (by simpa using hx))) t ht

/-- At each fixed time, the cutoff tail tends to zero by dominated convergence
against the actual second moment. -/
theorem tailPairing_tendsto (hd : 2 ≤ d) [NeZero d]
    (μ : Measure (Space d)) (z : Space d)
    (hμ : Standard μ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => tailPairing (tagLaw μ z 1) t n) atTop (𝓝 0) := by
  have hlin := tagLaw_linear hd μ z hμ
  have hp : IsProbabilityMeasure (tagLaw μ z 1 t) := hlin.prob t ht
  have h2 : SecondMoments (tagLaw μ z 1 t) := hlin.second t ht
  have hcut := cutEnvelope_pairing_tendsto (tagLaw μ z 1 t) hp h2
  have hEq (n : ℕ) : tailPairing (tagLaw μ z 1) t n =
      1+(∫ x, r2 x ∂tagLaw μ z 1 t)-pairing (tagLaw μ z 1 t) (cutEnvelope n) :=
    tailPairing_eq hd μ z hμ n ht
  rw [show (fun n => tailPairing (tagLaw μ z 1) t n) =
      (fun n => 1+(∫ x, r2 x ∂tagLaw μ z 1 t)-pairing (tagLaw μ z 1 t) (cutEnvelope n)) by
      funext n; exact hEq n]
  have hconst : Tendsto (fun _ : ℕ =>
      1+(∫ x, r2 x ∂tagLaw μ z 1 t)) atTop
      (𝓝 (1+(∫ x, r2 x ∂tagLaw μ z 1 t))) := tendsto_const_nhds
  have h := hconst.sub hcut
  simpa [sub_self] using h

/-- Cutoff approximation for every continuous function of at most quadratic
growth, with its error priced by the second-moment tail. -/
theorem pairing_cut_error (ν : Curve d) (t : ℝ)
    (hp : IsProbabilityMeasure (ν t)) (h2 : SecondMoments (ν t))
    (f : Space d → ℝ) (hf : Continuous f) (C : ℝ)
    (hbound : ∀ x, |f x| ≤ C*(1+r2 x)) (n : ℕ) :
    dist (pairing (ν t) f) (pairing (ν t) (fun x => cut n x*f x)) ≤
      C * pairing (ν t) (tailEnvelope n) := by
  let νt := ν t
  letI : IsProbabilityMeasure νt := hp
  letI : IsFiniteMeasure νt := probability_finite hp
  have hbase : Integrable (fun x : Space d => 1+r2 x) νt :=
    (integrable_const 1).add h2.total.integrable
  have hfi : Integrable f νt := by
    apply (hbase.const_mul C).mono' hf.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact hbound x
  have hcutf : Integrable (fun x => cut n x*f x) νt :=
    ((smooth_cut n).continuous.mul hf).integrable_of_hasCompactSupport
      ((cut_compact n).mul_right)
  have htail : Integrable (tailEnvelope n) νt := by
    apply hbase.mono'
      ((continuous_const.sub (smooth_cut n).continuous).mul
        (continuous_const.add smooth_r2.continuous)).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    have hcut0 : 0 ≤ cut n x := bump.nonneg
    have hcut1 : cut n x ≤ 1 := bump.le_one
    have hb : 0 ≤ 1+r2 x := by linarith [r2_nonneg x]
    change |(1-cut n x)*(1+r2 x)| ≤ 1+r2 x
    rw [abs_of_nonneg (mul_nonneg (by linarith) hb)]
    exact mul_le_of_le_one_left hb (by linarith)
  have hpoint (x : Space d) :
      ‖(1-cut n x)*f x‖ ≤ C*tailEnvelope n x := by
    have hcut0 : 0 ≤ cut n x := bump.nonneg
    have hcut1 : cut n x ≤ 1 := bump.le_one
    have htail0 : 0 ≤ 1-cut n x := by linarith
    have hbase0 : 0 ≤ 1+r2 x := by linarith [r2_nonneg x]
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg htail0,Real.norm_eq_abs]
    calc
      (1-cut n x)*|f x| ≤ (1-cut n x)*(C*(1+r2 x)) :=
        mul_le_mul_of_nonneg_left (hbound x) htail0
      _ = C*tailEnvelope n x := by
        dsimp [tailEnvelope]
        ring
  have hdiff : Integrable (fun x : Space d => (1-cut n x)*f x) νt := by
    have hraw := hfi.sub hcutf
    convert hraw using 1
    funext x
    change (1-cut n x)*f x = f x-cut n x*f x
    ring
  rw [dist_eq_norm,pairing,pairing,← integral_sub hfi hcutf]
  have hrewrite : (fun x : Space d => f x-cut n x*f x) =
      (fun x => (1-cut n x)*f x) := by
    funext x
    ring
  rw [hrewrite]
  calc
    ‖∫ x, (1-cut n x)*f x ∂νt‖ ≤
        ∫ x, ‖(1-cut n x)*f x‖ ∂νt :=
      norm_integral_le_integral_norm (fun x => (1-cut n x)*f x)
    _ ≤ ∫ x, C*tailEnvelope n x ∂νt :=
      integral_mono_ae hdiff.norm (htail.const_mul C)
        (ae_of_all _ hpoint)
    _ = C * pairing νt (tailEnvelope n) := by
      rw [integral_const_mul]
      rfl

private theorem tailPairing_nonneg (ν : Curve d) (t : ℝ) (n : ℕ) :
    0 ≤ pairing (ν t) (tailEnvelope n) := by
  unfold pairing tailEnvelope
  apply integral_nonneg
  intro x
  have hcut0 : 0 ≤ cut n x := bump.nonneg
  have hcut1 : cut n x ≤ 1 := by unfold cut; exact bump.le_one
  exact mul_nonneg (by linarith) (by linarith [r2_nonneg x])

/-- Actual tagged-law pairings against continuous quadratic-growth tests are
continuous in time. The proof uses only weak continuity on compact tests and
continuity of the second moment. -/
theorem tagLaw_pairing_quadratic_continuous (hd : 2 ≤ d) [NeZero d]
    (μ : Measure (Space d)) (z : Space d)
    (hμ : Standard μ) (f : Space d → ℝ) (hf : Continuous f) (C : ℝ)
    (hbound : ∀ x, |f x| ≤ C*(1+r2 x)) :
    ContinuousOn (fun t => pairing (tagLaw μ z 1 t) f) (Ici (0:ℝ)) := by
  have hlin := tagLaw_linear hd μ z hμ
  have hC : 0 ≤ C := by
    have h0 := hbound 0
    have hr0 : r2 (0 : Space d) = 0 := by simp [r2]
    have habs : 0 ≤ |f 0| := abs_nonneg _
    rw [hr0] at h0
    nlinarith
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε/(8*(C+1))
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have htailLimit := tailPairing_tendsto hd μ z hμ ht
  have htailScaled : Tendsto
      (fun n => C*tailPairing (tagLaw μ z 1) t n) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul htailLimit
  obtain ⟨n,hn⟩ := (htailScaled.eventually (Iio_mem_nhds hη)).exists
  have hn0 : C*tailPairing (tagLaw μ z 1) t n < η := hn
  have htailCont := (tailPairing_continuousOn hd μ z hμ n) t ht
  have htailScaledCont : ContinuousWithinAt
      (fun s => C*tailPairing (tagLaw μ z 1) s n) (Ici (0:ℝ)) t :=
    (continuous_const : Continuous (fun _ : ℝ => C)).continuousWithinAt.mul htailCont
  have hnearTail : ∀ᶠ s in 𝓝[Ici (0:ℝ)] t,
      dist (C*tailPairing (tagLaw μ z 1) s n)
        (C*tailPairing (tagLaw μ z 1) t n) < η :=
    Metric.tendsto_nhds.mp htailScaledCont η hη
  have hcut : ContinuousOn
      (fun s => pairing (tagLaw μ z 1 s) (fun x => cut n x*f x)) (Ici (0:ℝ)) := by
    apply hlin.cont
    · exact (smooth_cut n).continuous.mul hf
    · exact (cut_compact n).mul_right
  have hnearCut : ∀ᶠ s in 𝓝[Ici (0:ℝ)] t,
      dist (pairing (tagLaw μ z 1 s) (fun x => cut n x*f x))
        (pairing (tagLaw μ z 1 t) (fun x => cut n x*f x)) < ε/2 :=
    Metric.tendsto_nhds.mp (hcut t ht) (ε/2) (by positivity)
  filter_upwards [hnearTail,hnearCut,self_mem_nhdsWithin] with s hsTail hsCut hs
  have hs0 : 0 ≤ s := by simpa using hs
  have htailDiff : |C*tailPairing (tagLaw μ z 1) s n-
      C*tailPairing (tagLaw μ z 1) t n| < η := by
    simpa only [Real.dist_eq] using hsTail
  have htailS : C*tailPairing (tagLaw μ z 1) s n < 2*η := by
    have hdiff := (abs_lt.mp htailDiff).2
    linarith [hn0]
  have htailT : 0 ≤ C*tailPairing (tagLaw μ z 1) t n :=
    mul_nonneg hC (tailPairing_nonneg (tagLaw μ z 1) t n)
  have hsErr := pairing_cut_error (tagLaw μ z 1) s (hlin.prob s hs0)
    (hlin.second s hs0) f hf C hbound n
  have htErr := pairing_cut_error (tagLaw μ z 1) t (hlin.prob t ht)
    (hlin.second t ht) f hf C hbound n
  have htri : dist (pairing (tagLaw μ z 1 s) f) (pairing (tagLaw μ z 1 t) f) ≤
      dist (pairing (tagLaw μ z 1 s) f)
          (pairing (tagLaw μ z 1 s) (fun x => cut n x*f x)) +
        dist (pairing (tagLaw μ z 1 s) (fun x => cut n x*f x))
          (pairing (tagLaw μ z 1 t) (fun x => cut n x*f x)) +
        dist (pairing (tagLaw μ z 1 t) (fun x => cut n x*f x))
          (pairing (tagLaw μ z 1 t) f) := by
    exact dist_triangle4 _ _ _ _
  calc
    dist (pairing (tagLaw μ z 1 s) f) (pairing (tagLaw μ z 1 t) f) ≤ _ := htri
    _ ≤ C*tailPairing (tagLaw μ z 1) s n + ε/2 +
        C*tailPairing (tagLaw μ z 1) t n := by
      have htErr' : dist (pairing (tagLaw μ z 1 t) (fun x => cut n x*f x))
          (pairing (tagLaw μ z 1 t) f) ≤ C*tailPairing (tagLaw μ z 1) t n := by
        rw [dist_comm]
        simpa [tailPairing] using htErr
      simpa [tailPairing] using
        add_le_add (add_le_add hsErr hsCut.le) htErr'
    _ < ε := by
      have hden : 0 < 8*(C+1) := by positivity
      have hfrac : 3*(ε/(8*(C+1))) ≤ 3*ε/8 := by
        calc
          3*(ε/(8*(C+1))) = (3*ε)/(8*(C+1)) := by ring
          _ ≤ (3*ε)/8 := div_le_div_of_nonneg_left (by positivity)
            (by norm_num) (by nlinarith [hC])
      dsimp [η] at htailS hn0
      nlinarith [htailS,hn0,hfrac,hε,hC]

/-- Complex cutoff error estimate, with the same second-moment tail and no
additional moment assumptions. -/
theorem complexPairing_cut_error (ν : Curve d) (t : ℝ)
    (hp : IsProbabilityMeasure (ν t)) (h2 : SecondMoments (ν t))
    (f : Space d → ℂ) (hf : Continuous f) (C : ℝ)
    (hbound : ∀ x, ‖f x‖ ≤ C*(1+r2 x)) (n : ℕ) :
    ‖complexPairing ν t f - complexPairing ν t (fun x => cut n x*f x)‖ ≤
      C*pairing (ν t) (tailEnvelope n) := by
  let μt := ν t
  letI : IsProbabilityMeasure μt := hp
  letI : IsFiniteMeasure μt := probability_finite hp
  have hbase : Integrable (fun x : Space d => 1+r2 x) μt :=
    (integrable_const 1).add h2.total.integrable
  have hfi : Integrable f μt := by
    apply (hbase.const_mul C).mono' hf.aestronglyMeasurable
    filter_upwards [] with x
    exact hbound x
  have hcutf : Integrable (fun x => cut n x*f x) μt := by
    have hcont := (Complex.continuous_ofReal.comp (smooth_cut n).continuous).mul hf
    exact hcont.integrable_of_hasCompactSupport
      ((cut_compact n).comp_left rfl).mul_right
  have htail : Integrable (tailEnvelope n) μt := by
    apply hbase.mono'
      ((continuous_const.sub (smooth_cut n).continuous).mul
        (continuous_const.add smooth_r2.continuous)).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    have hcut0 : 0 ≤ cut n x := bump.nonneg
    have hcut1 : cut n x ≤ 1 := by unfold cut; exact bump.le_one
    have hb : 0 ≤ 1+r2 x := by linarith [r2_nonneg x]
    change |(1-cut n x)*(1+r2 x)| ≤ 1+r2 x
    rw [abs_of_nonneg (mul_nonneg (by linarith) hb)]
    exact mul_le_of_le_one_left hb (by linarith)
  have hdiff : Integrable (fun x : Space d => (1-cut n x)*f x) μt := by
    have hraw := hfi.sub hcutf
    convert hraw using 1
    funext x
    change (1-cut n x)*f x = f x-cut n x*f x
    ring
  have hpoint (x : Space d) :
      ‖(1-cut n x)*f x‖ ≤ C*tailEnvelope n x := by
    have hcut0 : 0 ≤ cut n x := bump.nonneg
    have hcut1 : cut n x ≤ 1 := by unfold cut; exact bump.le_one
    have htail0 : 0 ≤ 1-cut n x := by linarith
    rw [norm_mul,
      show (1:ℂ)-(cut n x:ℂ) = ((1-cut n x:ℝ):ℂ) by norm_num,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg htail0]
    calc
      (1-cut n x)*‖f x‖ ≤ (1-cut n x)*(C*(1+r2 x)) :=
        mul_le_mul_of_nonneg_left (hbound x) htail0
      _ = C*tailEnvelope n x := by dsimp [tailEnvelope]; ring
  change ‖(∫ x, f x ∂μt)-(∫ x, cut n x*f x ∂μt)‖ ≤ _
  rw [← integral_sub hfi hcutf]
  have hrewrite : (fun x : Space d => f x-cut n x*f x) =
      (fun x => (1-cut n x)*f x) := by
    funext x
    ring
  rw [hrewrite]
  calc
    ‖∫ x, (1-cut n x)*f x ∂μt‖ ≤
        ∫ x, ‖(1-cut n x)*f x‖ ∂μt :=
      norm_integral_le_integral_norm (fun x => (1-cut n x)*f x)
    _ ≤ ∫ x, C*tailEnvelope n x ∂μt :=
      integral_mono_ae hdiff.norm (htail.const_mul C) (ae_of_all _ hpoint)
    _ = C*pairing μt (tailEnvelope n) := by
      rw [integral_const_mul]
      rfl

/-- A compactly supported complex test changes its pairing by at most its
uniform change on the cutoff support. -/
private theorem complexPairing_cut_variation (ν : Curve d) (t : ℝ)
    (hp : IsProbabilityMeasure (ν t)) (p q : Space d → ℂ)
    (hpC : Continuous p) (hqC : Continuous q) (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ x ∈ tsupport (cut n), ‖p x-q x‖ ≤ ε) :
    ‖complexPairing ν t (fun x => cut n x*p x) -
      complexPairing ν t (fun x => cut n x*q x)‖ ≤ ε := by
  let μt := ν t
  letI : IsProbabilityMeasure μt := hp
  letI : IsFiniteMeasure μt := probability_finite hp
  have hpInt : Integrable (fun x => cut n x*p x) μt := by
    have hcont := (Complex.continuous_ofReal.comp (smooth_cut n).continuous).mul hpC
    exact hcont.integrable_of_hasCompactSupport
      ((cut_compact n).comp_left rfl).mul_right
  have hqInt : Integrable (fun x => cut n x*q x) μt := by
    have hcont := (Complex.continuous_ofReal.comp (smooth_cut n).continuous).mul hqC
    exact hcont.integrable_of_hasCompactSupport
      ((cut_compact n).comp_left rfl).mul_right
  have hdiff : Integrable (fun x : Space d => cut n x*p x-cut n x*q x) μt :=
    hpInt.sub hqInt
  have hpoint (x : Space d) : ‖cut n x*p x-cut n x*q x‖ ≤ ε := by
    have hcut0 : 0 ≤ cut n x := bump.nonneg
    have hcut1 : cut n x ≤ 1 := by unfold cut; exact bump.le_one
    have hfactor : cut n x*p x-cut n x*q x = (cut n x : ℂ)*(p x-q x) := by ring
    rw [hfactor,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcut0]
    by_cases hx : x ∈ tsupport (cut n)
    · calc
        cut n x*‖p x-q x‖ ≤ cut n x*ε := mul_le_mul_of_nonneg_left (hclose x hx) hcut0
        _ ≤ 1*ε := mul_le_mul_of_nonneg_right hcut1 hε
        _ = ε := by ring
    · have hzero : cut n x = 0 := by
        by_contra hne
        apply hx
        exact subset_closure (Function.mem_support.mpr hne)
      simp [hzero,hε]
  change ‖(∫ x, cut n x*p x ∂μt)-(∫ x, cut n x*q x ∂μt)‖ ≤ ε
  rw [← integral_sub hpInt hqInt]
  calc
    ‖∫ x, cut n x*p x-cut n x*q x ∂μt‖ ≤
        ∫ x, ‖cut n x*p x-cut n x*q x‖ ∂μt :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _x, ε ∂μt := integral_mono_ae hdiff.norm (integrable_const ε)
      (ae_of_all _ hpoint)
    _ = ε := by simp [Measure.real_def]

/-- The compactly supported part of a jointly continuous complex test family
has continuous pairing over an arbitrary compact metric parameter set. -/
private theorem complexCutFamily_continuousWithinAt
    {E : Type*} [MetricSpace E] (hd : 2 ≤ d) [NeZero d]
    (μ : Measure (Space d)) (z : Space d)
    (hμ : Standard μ) (K : Set E) (hK : IsCompact K)
    (s : E → ℝ) (hs : Continuous s) (hs0 : ∀ u ∈ K, 0 ≤ s u)
    (f : E × Space d → ℂ) (hf : Continuous f) (n : ℕ)
    {u₀ : E} (hu₀ : u₀ ∈ K) :
    ContinuousWithinAt
      (fun u => complexPairing (tagLaw μ z 1) (s u)
        (fun x => cut n x*f (u,x))) K u₀ := by
  let hlin := tagLaw_linear hd μ z hμ
  let A : Set (Space d) := tsupport (cut n)
  have hA : IsCompact A := by dsimp [A]; exact (cut_compact n).isCompact
  let f₀ : Space d → ℂ := fun x => f (u₀,x)
  have hf₀ : Continuous f₀ := hf.comp (continuous_const.prodMk continuous_id)
  let fR : Space d → ℝ := fun x => cut n x*(f₀ x).re
  let fI : Space d → ℝ := fun x => cut n x*(f₀ x).im
  have hfR : Continuous fR := by
    dsimp [fR]
    exact (smooth_cut n).continuous.mul (Complex.continuous_re.comp hf₀)
  have hfI : Continuous fI := by
    dsimp [fI]
    exact (smooth_cut n).continuous.mul (Complex.continuous_im.comp hf₀)
  have hfcR : HasCompactSupport fR := by
    dsimp [fR]
    exact (cut_compact n).mul_right
  have hfcI : HasCompactSupport fI := by
    dsimp [fI]
    exact (cut_compact n).mul_right
  have htimeR : ContinuousOn
      (fun t => pairing (tagLaw μ z 1 t) fR) (Ici (0:ℝ)) := hlin.cont fR hfR hfcR
  have htimeI : ContinuousOn
      (fun t => pairing (tagLaw μ z 1 t) fI) (Ici (0:ℝ)) := hlin.cont fI hfI hfcI
  have hcompR : ContinuousOn
      (fun u => pairing (tagLaw μ z 1 (s u)) fR) K :=
    htimeR.comp hs.continuousOn (fun u hu => Set.mem_Ici.mpr (hs0 u hu))
  have hcompI : ContinuousOn
      (fun u => pairing (tagLaw μ z 1 (s u)) fI) K :=
    htimeI.comp hs.continuousOn (fun u hu => Set.mem_Ici.mpr (hs0 u hu))
  let fixed : E → ℂ := fun u => complexPairing (tagLaw μ z 1) (s u)
    (fun x => cut n x*f₀ x)
  have hfixedInt (u : E) (hu : u ∈ K) :
      Integrable (fun x => cut n x*f₀ x) (tagLaw μ z 1 (s u)) := by
    have hp : IsProbabilityMeasure (tagLaw μ z 1 (s u)) := hlin.prob (s u) (hs0 u hu)
    letI : IsProbabilityMeasure (tagLaw μ z 1 (s u)) := hp
    letI : IsFiniteMeasure (tagLaw μ z 1 (s u)) := probability_finite hp
    have hcont := (Complex.continuous_ofReal.comp (smooth_cut n).continuous).mul hf₀
    exact hcont.integrable_of_hasCompactSupport
      ((cut_compact n).comp_left rfl).mul_right
  have hfixedReEq (u : E) (hu : u ∈ K) :
      (fixed u).re = pairing (tagLaw μ z 1 (s u)) fR := by
    change RCLike.re (∫ x, (cut n x : ℂ)*f₀ x ∂tagLaw μ z 1 (s u)) = _
    rw [← integral_re (hfixedInt u hu)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp [fR]
  have hfixedImEq (u : E) (hu : u ∈ K) :
      (fixed u).im = pairing (tagLaw μ z 1 (s u)) fI := by
    change RCLike.im (∫ x, (cut n x : ℂ)*f₀ x ∂tagLaw μ z 1 (s u)) = _
    rw [← integral_im (hfixedInt u hu)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp [fI]
  have hfixedRe : ContinuousOn (fun u => (fixed u).re) K :=
    hcompR.congr (fun u hu => hfixedReEq u hu)
  have hfixedIm : ContinuousOn (fun u => (fixed u).im) K :=
    hcompI.congr (fun u hu => hfixedImEq u hu)
  have hfixedOfRe : ContinuousOn (fun u => ((fixed u).re : ℂ)) K :=
    Complex.continuous_ofReal.continuousOn.comp hfixedRe (fun _ _ => Set.mem_univ _)
  have hfixedOfIm : ContinuousOn (fun u => ((fixed u).im : ℂ)) K :=
    Complex.continuous_ofReal.continuousOn.comp hfixedIm (fun _ _ => Set.mem_univ _)
  have hfixed : ContinuousOn fixed K := by
    have hsum : ContinuousOn
        (fun u => ((fixed u).re : ℂ)+((fixed u).im : ℂ)*Complex.I) K :=
      hfixedOfRe.add (hfixedOfIm.mul continuousOn_const)
    apply hsum.congr
    intro u hu
    exact (Complex.re_add_im (fixed u)).symm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε/4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod hA).uniformContinuousOn_of_continuous hf.continuousOn) η hη
  have hnearDist : ∀ᶠ u in 𝓝[K] u₀, dist u u₀ < δ :=
    (Metric.tendsto_nhds.mp
      (show ContinuousWithinAt (fun u : E => dist u u₀) K u₀ from
        (continuous_id.dist continuous_const).continuousWithinAt) δ hδ).mono
      (fun u hu => by
        simpa [dist_self,Real.dist_eq,
          abs_of_nonneg (dist_nonneg : 0 ≤ dist u u₀)] using hu)
  have hfixedNear : ∀ᶠ u in 𝓝[K] u₀, dist (fixed u) (fixed u₀) < ε/2 :=
    Metric.tendsto_nhds.mp (hfixed u₀ hu₀) (ε/2) (by positivity)
  filter_upwards [hnearDist,hfixedNear,self_mem_nhdsWithin] with u huDist huFixed hu
  have hvar (x : Space d) (hx : x ∈ A) : ‖f (u,x)-f (u₀,x)‖ ≤ η := by
    have hdu : dist (u,x) (u₀,x) < δ := by
      simpa [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist x x)] using huDist
    have h := hmod (u,x) ⟨hu,hx⟩ (u₀,x) ⟨hu₀,hx⟩ hdu
    simpa only [dist_eq_norm] using h.le
  have hp : IsProbabilityMeasure (tagLaw μ z 1 (s u)) := hlin.prob (s u) (hs0 u hu)
  have htestVariation :
      ‖complexPairing (tagLaw μ z 1) (s u) (fun x => cut n x*f (u,x))-
        fixed u‖ ≤ η := by
    have hfᵤ : Continuous (fun x => f (u,x)) := hf.comp (continuous_const.prodMk continuous_id)
    simpa [fixed,A] using complexPairing_cut_variation
      (tagLaw μ z 1) (s u) hp (fun x => f (u,x)) f₀ hfᵤ hf₀ n η hη.le hvar
  have htri := dist_triangle
    (complexPairing (tagLaw μ z 1) (s u) (fun x => cut n x*f (u,x)))
    (fixed u) (fixed u₀)
  have hnear : dist
      (complexPairing (tagLaw μ z 1) (s u) (fun x => cut n x*f (u,x)))
      (fixed u₀) < ε := by
    have hvarDist : dist
        (complexPairing (tagLaw μ z 1) (s u) (fun x => cut n x*f (u,x))) (fixed u) ≤ η := by
      rw [dist_eq_norm]
      exact htestVariation
    have hbaseDist : dist (fixed u) (fixed u₀) < ε/2 := huFixed
    have hsum : dist
        (complexPairing (tagLaw μ z 1) (s u) (fun x => cut n x*f (u,x)))
        (fixed u₀) ≤ η + dist (fixed u) (fixed u₀) := by
      calc
        _ ≤ dist
            (complexPairing (tagLaw μ z 1) (s u) (fun x => cut n x*f (u,x)))
            (fixed u) + dist (fixed u) (fixed u₀) := htri
        _ ≤ η + dist (fixed u) (fixed u₀) :=
          add_le_add_left hvarDist (dist (fixed u) (fixed u₀))
    dsimp [η] at hsum
    linarith [hsum,hbaseDist,hε]
  simpa [fixed,f₀] using hnear

/-- Uniform second-moment tails lift joint continuity of a complex test family
to continuity of its actual tagged-law pairing over any compact metric
parameter set. The time map is allowed to vary with the parameter. -/
theorem tagLaw_parametric_complex_pairing_continuous
    {E : Type*} [MetricSpace E] (hd : 2 ≤ d) [NeZero d]
    (μ : Measure (Space d)) (z : Space d)
    (hμ : Standard μ) (K : Set E) (hK : IsCompact K)
    (s : E → ℝ) (hs : Continuous s) (hs0 : ∀ u ∈ K, 0 ≤ s u)
    (f : E × Space d → ℂ) (hf : Continuous f) (C : ℝ)
    (hbound : ∀ u ∈ K, ∀ x, ‖f (u,x)‖ ≤ C*(1+r2 x)) :
    ContinuousOn
      (fun u => complexPairing (tagLaw μ z 1) (s u) (fun x => f (u,x))) K := by
  have hlin := tagLaw_linear hd μ z hμ
  intro u₀ hu₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hC : 0 ≤ C := by
    have h0 := hbound u₀ hu₀ (0 : Space d)
    have hr0 : r2 (0 : Space d) = 0 := by simp [r2]
    rw [hr0] at h0
    have hn : 0 ≤ ‖f (u₀,0)‖ := norm_nonneg _
    nlinarith
  let η : ℝ := ε/(8*(C+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have htailLimit := tailPairing_tendsto hd μ z hμ (hs0 u₀ hu₀)
  have htailScaled : Tendsto
      (fun n => C*tailPairing (tagLaw μ z 1) (s u₀) n) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul htailLimit
  obtain ⟨n,hn⟩ := (htailScaled.eventually (Iio_mem_nhds hη)).exists
  have hn0 : C*tailPairing (tagLaw μ z 1) (s u₀) n < η := hn
  have htailOn : ContinuousOn
      (fun u => tailPairing (tagLaw μ z 1) (s u) n) K :=
    (tailPairing_continuousOn hd μ z hμ n).comp hs.continuousOn
      (fun u hu => Set.mem_Ici.mpr (hs0 u hu))
  have htailScaledOn : ContinuousOn
      (fun u => C*tailPairing (tagLaw μ z 1) (s u) n) K :=
    (continuousOn_const (c := C)).mul htailOn
  have hnearTail : ∀ᶠ u in 𝓝[K] u₀,
      dist (C*tailPairing (tagLaw μ z 1) (s u) n)
        (C*tailPairing (tagLaw μ z 1) (s u₀) n) < η :=
    Metric.tendsto_nhds.mp (htailScaledOn u₀ hu₀) η hη
  have hcutNear : ∀ᶠ u in 𝓝[K] u₀,
      dist (complexPairing (tagLaw μ z 1) (s u) (fun x => cut n x*f (u,x)))
        (complexPairing (tagLaw μ z 1) (s u₀) (fun x => cut n x*f (u₀,x))) < ε/2 :=
    Metric.tendsto_nhds.mp
      (complexCutFamily_continuousWithinAt hd μ z hμ K hK s hs hs0 f hf n hu₀)
      (ε/2) (by positivity)
  filter_upwards [hnearTail,hcutNear,self_mem_nhdsWithin] with u huTail huCut hu
  have huK : u ∈ K := hu
  have hu0 : 0 ≤ s u := hs0 u huK
  have htailDiff : |C*tailPairing (tagLaw μ z 1) (s u) n-
      C*tailPairing (tagLaw μ z 1) (s u₀) n| < η := by
    simpa only [Real.dist_eq] using huTail
  have htailU : C*tailPairing (tagLaw μ z 1) (s u) n < 2*η := by
    have hdiff := (abs_lt.mp htailDiff).2
    linarith [hn0]
  have hpU : IsProbabilityMeasure (tagLaw μ z 1 (s u)) := hlin.prob (s u) hu0
  have hpU₀ : IsProbabilityMeasure (tagLaw μ z 1 (s u₀)) :=
    hlin.prob (s u₀) (hs0 u₀ hu₀)
  have hfu : Continuous (fun x => f (u,x)) := hf.comp (continuous_const.prodMk continuous_id)
  have hfu₀ : Continuous (fun x => f (u₀,x)) := hf.comp (continuous_const.prodMk continuous_id)
  have hErrU : dist
      (complexPairing (tagLaw μ z 1) (s u) (fun x => f (u,x)))
      (complexPairing (tagLaw μ z 1) (s u) (fun x => cut n x*f (u,x))) ≤
        C*tailPairing (tagLaw μ z 1) (s u) n := by
    rw [dist_eq_norm]
    exact complexPairing_cut_error (tagLaw μ z 1) (s u) hpU
      (hlin.second (s u) hu0) (fun x => f (u,x)) hfu C
      (hbound u huK) n
  have hErrU₀ : dist
      (complexPairing (tagLaw μ z 1) (s u₀) (fun x => cut n x*f (u₀,x)))
      (complexPairing (tagLaw μ z 1) (s u₀) (fun x => f (u₀,x))) ≤
        C*tailPairing (tagLaw μ z 1) (s u₀) n := by
    rw [dist_comm,dist_eq_norm]
    exact complexPairing_cut_error (tagLaw μ z 1) (s u₀) hpU₀
      (hlin.second (s u₀) (hs0 u₀ hu₀)) (fun x => f (u₀,x)) hfu₀ C
      (hbound u₀ hu₀) n
  have htri := dist_triangle4
    (complexPairing (tagLaw μ z 1) (s u) (fun x => f (u,x)))
    (complexPairing (tagLaw μ z 1) (s u) (fun x => cut n x*f (u,x)))
    (complexPairing (tagLaw μ z 1) (s u₀) (fun x => cut n x*f (u₀,x)))
    (complexPairing (tagLaw μ z 1) (s u₀) (fun x => f (u₀,x)))
  have hfrac : 3*(ε/(8*(C+1))) ≤ 3*ε/8 := by
    have hden : 0 < 8*(C+1) := by positivity
    calc
      3*(ε/(8*(C+1))) = (3*ε)/(8*(C+1)) := by ring
      _ ≤ (3*ε)/8 := div_le_div_of_nonneg_left (by positivity)
        (by norm_num) (by nlinarith [hC])
  calc
    dist (complexPairing (tagLaw μ z 1) (s u) (fun x => f (u,x)))
      (complexPairing (tagLaw μ z 1) (s u₀) (fun x => f (u₀,x))) ≤ _ := htri
    _ ≤ C*tailPairing (tagLaw μ z 1) (s u) n + ε/2 +
        C*tailPairing (tagLaw μ z 1) (s u₀) n := by
      have hmid : dist
          (complexPairing (tagLaw μ z 1) (s u) (fun x => cut n x*f (u,x)))
          (complexPairing (tagLaw μ z 1) (s u₀) (fun x => cut n x*f (u₀,x))) < ε/2 := huCut
      exact add_le_add (add_le_add hErrU hmid.le) hErrU₀
    _ < ε := by
      dsimp [η] at htailU hn0
      nlinarith [htailU,hn0,hfrac,hε,hC]

end HighLaw28
end
end Landau.Sharp
