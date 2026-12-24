module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Landau.RootPlane
public import Landau.PlaneDeterminant
public import Landau.Fourier
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# The physical-space Fourier bridge

This file records the rotation representation and actual circle coefficients used to connect the
sequence estimate in `Landau.Fourier` to the planar differential quantities in `RootPlane`.
-/

namespace Landau.FourierBridge

open MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev Plane := Fin 2 → ℝ

/-- The complex coordinate associated to a point in the plane. -/
def toComplex (x : Plane) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

/-- A point of the plane from its complex coordinate. -/
def ofComplex (z : ℂ) : Plane := fun i => if i = 0 then z.re else z.im

/-- Rotation by angle `θ`, expressed as complex multiplication by `exp (θ I)`. -/
def rotate (θ : ℝ) (x : Plane) : Plane := ofComplex (Complex.exp ((θ : ℂ) * Complex.I) * toComplex x)

@[simp] theorem ofComplex_zero (z : ℂ) : ofComplex z 0 = z.re := by simp [ofComplex]

@[simp] theorem ofComplex_one (z : ℂ) : ofComplex z 1 = z.im := by
  simp [ofComplex]

@[simp] theorem toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z := by
  simp [toComplex]

@[simp] theorem rotate_toComplex (θ : ℝ) (x : Plane) :
    toComplex (rotate θ x) = Complex.exp ((θ : ℂ) * Complex.I) * toComplex x := by
  simp [rotate]

theorem rotate_coordinates (θ : ℝ) (x : Plane) :
    rotate θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 ∧
    rotate θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by
  constructor <;>
    simp [rotate, ofComplex, toComplex, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

theorem rotate_periodic (x : Plane) : rotate (2 * Real.pi) x = x := by
  ext i
  have h := rotate_coordinates (2 * Real.pi) x
  have hc : Real.cos (2 * Real.pi) = 1 := by rw [Real.cos_two_pi]
  have hs : Real.sin (2 * Real.pi) = 0 := by rw [Real.sin_two_pi]
  fin_cases i <;> simp_all

@[simp] theorem rotate_zero (x : Plane) : rotate 0 x = x := by
  ext i
  fin_cases i <;> simp [rotate, ofComplex, toComplex]

def rotateMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
  else (if j = 0 then Real.sin θ else Real.cos θ)

theorem rotateMatrix_det (θ : ℝ) : Matrix.det (rotateMatrix θ) = 1 := by
  simp [rotateMatrix, Matrix.det_fin_two]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem rotate_eq_matrix (θ : ℝ) (x : Plane) :
    rotate θ x = (rotateMatrix θ).mulVec x := by
  ext i
  have hc := rotate_coordinates θ x
  fin_cases i <;> simp [rotateMatrix, Matrix.mulVec, dotProduct, hc.1, hc.2]
  ring

theorem rotate_measurePreserving (θ : ℝ) : MeasurePreserving (rotate θ) (volume : Measure Plane)
    (volume : Measure Plane) := by
  have hd : Matrix.det (rotateMatrix θ) ≠ 0 := by rw [rotateMatrix_det]; norm_num
  have hfun : rotate θ = fun x => (rotateMatrix θ).mulVec x := by
    funext x
    exact rotate_eq_matrix θ x
  have hcont : Continuous (rotate θ) := by
    rw [hfun]
    fun_prop
  refine ⟨hcont.measurable, ?_⟩
  rw [hfun]
  change Measure.map (rotateMatrix θ).mulVecLin volume = volume
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hd]
  rw [rotateMatrix_det]
  norm_num

theorem ofComplex_toComplex (x : Plane) : ofComplex (toComplex x) = x := by
  ext i
  fin_cases i <;> simp [ofComplex, toComplex]

theorem toComplex_injective : Function.Injective toComplex := by
  intro x y h
  have hh := congrArg ofComplex h
  simpa only [ofComplex_toComplex] using hh

theorem rotate_neg_left (θ : ℝ) (x : Plane) : rotate (-θ) (rotate θ x) = x := by
  apply toComplex_injective
  rw [rotate_toComplex, rotate_toComplex, ← mul_assoc, ← Complex.exp_add]
  have ha : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [ha, Complex.exp_zero]
  simp

theorem rotate_neg_right (θ : ℝ) (x : Plane) : rotate θ (rotate (-θ) x) = x := by
  simpa only [neg_neg] using rotate_neg_left (-θ) x

theorem rotate_measurableEmbedding (θ : ℝ) : MeasurableEmbedding (rotate θ) := by
  have hmp := rotate_measurePreserving θ
  have hinj : Function.Injective (rotate θ) := by
    intro x y h
    have hh := congrArg (rotate (-θ)) h
    rw [rotate_neg_left, rotate_neg_left] at hh
    exact hh
  refine ⟨hinj, hmp.measurable, ?_⟩
  intro s hs
  rw [show rotate θ '' s = (rotate (-θ)) ⁻¹' s by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change rotate (-θ) (rotate θ x) ∈ s
      rw [rotate_neg_left]
      exact hx
    · intro hy
      refine ⟨rotate (-θ) y, hy, ?_⟩
      exact rotate_neg_right θ y]
  exact (rotate_measurePreserving (-θ)).measurable hs

def period : ℝ := 2 * Real.pi

theorem period_pos : 0 < period := by
  dsimp [period]
  positivity

/-- The actual normalized circle coefficient of an interval representative. -/
def modeCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn (show (0 : ℝ) < period from period_pos) f n

theorem modeCoeff_eq_interval (f : ℝ → ℂ) (n : ℤ) :
    modeCoeff f n = (period : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..period,
      AddCircle.fourier (-n) (θ : AddCircle period) • f θ := by
  change AddCircle.fourierCoeffOn (show (0 : ℝ) < period from period_pos) f n = _
  rw [AddCircle.fourierCoeffOn_eq_integral (a := (0 : ℝ)) (b := period) f n period_pos]
  simp only [sub_zero, one_div]
  apply congrArg (fun z : ℂ => (period : ℝ)⁻¹ • z)
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [show period - (0 : ℝ) = period by ring]

/-- Restrict a planar function to the orbit of `x` under rotations. -/
theorem orbit_continuous (x : Plane) : Continuous (fun θ => rotate θ x) := by
  have hR : Continuous (fun θ => rotate θ x) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun θ => rotate θ x (0 : Fin 2))
      rw [show (fun θ => rotate θ x 0) =
          fun θ => Real.cos θ * x 0 - Real.sin θ * x 1 by
          funext θ
          exact (rotate_coordinates θ x).1]
      fun_prop
    · change Continuous (fun θ => rotate θ x (1 : Fin 2))
      rw [show (fun θ => rotate θ x 1) =
          fun θ => Real.sin θ * x 0 + Real.cos θ * x 1 by
          funext θ
          exact (rotate_coordinates θ x).2]
      fun_prop
  exact hR

def trace (g : Plane → ℝ) (x : Plane) (θ : ℝ) : ℂ := g (rotate θ x)

theorem trace_continuous (g : Plane → ℝ) (hg : Continuous g) (x : Plane) :
    Continuous (trace g x) := by
  change Continuous (fun θ => (g (rotate θ x) : ℂ))
  exact Complex.continuous_ofReal.comp (hg.comp (orbit_continuous x))

theorem trace_periodic (g : Plane → ℝ) (x : Plane) :
    trace g x period = trace g x 0 := by
  unfold trace period
  rw [rotate_periodic, rotate_zero]

/-- A continuous orbit has genuine L² circle data, so its Fourier coefficients satisfy Parseval. -/
theorem trace_memLp (g : Plane → ℝ) (hg : Continuous g) (x : Plane) :
    MemLp (trace g x) 2 (volume.restrict (Set.Ioc 0 period)) := by
  have hcont := trace_continuous g hg x
  have hmeas : AEStronglyMeasurable (trace g x)
      (volume.restrict (Set.Ioc 0 period)) := hcont.measurable.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  have hsquare : Continuous (fun θ => ‖trace g x θ‖ ^ 2) := hcont.norm.pow 2
  have hIcc : IntegrableOn (fun θ => ‖trace g x θ‖ ^ 2)
      (Set.Icc 0 period) volume := hsquare.continuousOn.integrableOn_compact isCompact_Icc
  exact hIcc.mono_set Set.Ioc_subset_Icc_self

/-- Pointwise Parseval on the rotation orbit, with probability Haar normalization. -/
theorem trace_parseval (g : Plane → ℝ) (hg : Continuous g) (x : Plane) :
    ∑' n : ℤ, ‖modeCoeff (trace g x) n‖ ^ 2 =
      (period)⁻¹ * ∫ θ in (0 : ℝ)..period, ‖trace g x θ‖ ^ 2 := by
  simpa [modeCoeff, period, smul_eq_mul] using
    AddCircle.tsum_sq_fourierCoeffOn (a := (0 : ℝ)) (b := period)
      period_pos (trace_memLp g hg x)

def traceEnergy (g : Plane → ℝ) (x : Plane) : ℝ :=
  (period : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..period, ‖trace g x θ‖ ^ 2

theorem rotate_joint_continuous :
    Continuous (fun p : Plane × ℝ => rotate p.2 p.1) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : Plane × ℝ => rotate p.2 p.1 0)
    rw [show (fun p : Plane × ℝ => rotate p.2 p.1 0) =
        fun p => Real.cos p.2 * p.1 0 - Real.sin p.2 * p.1 1 by
        funext p
        exact (rotate_coordinates p.2 p.1).1]
    fun_prop
  · change Continuous (fun p : Plane × ℝ => rotate p.2 p.1 1)
    rw [show (fun p : Plane × ℝ => rotate p.2 p.1 1) =
        fun p => Real.sin p.2 * p.1 0 + Real.cos p.2 * p.1 1 by
        funext p
        exact (rotate_coordinates p.2 p.1).2]
    fun_prop

theorem traceEnergy_eq_setIntegral (g : Plane → ℝ) (x : Plane) :
    traceEnergy g x = (period : ℝ)⁻¹ *
      ∫ θ in Set.Ioc 0 period, (g (rotate θ x)) ^ 2 ∂volume := by
  rw [traceEnergy, intervalIntegral.integral_of_le period_pos.le]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with θ
  simp [trace, Complex.norm_real, sq_abs]

theorem traceEnergy_nonneg (g : Plane → ℝ) (x : Plane) : 0 ≤ traceEnergy g x := by
  unfold traceEnergy
  apply mul_nonneg (inv_nonneg.mpr period_pos.le)
  exact intervalIntegral.integral_nonneg period_pos.le (fun θ _ => sq_nonneg _)

/-- Integrated Parseval for an actual family of plane-valued orbit coefficients. The hypotheses
are precisely the L² integrability and total-energy summability needed to exchange the spatial
integral with the nonnegative Fourier series. -/
theorem integrated_trace_parseval (g : Plane → ℝ) (hg : Continuous g)
    (hcoeff : ∀ n : ℤ,
      Integrable (fun x : Plane => ‖modeCoeff (trace g x) n‖ ^ 2) volume)
    (hsum : Summable (fun n : ℤ =>
      ∫ x : Plane, ‖modeCoeff (trace g x) n‖ ^ 2 ∂volume)) :
    ∑' n : ℤ, ∫ x : Plane, ‖modeCoeff (trace g x) n‖ ^ 2 ∂volume =
      ∫ x : Plane, traceEnergy g x ∂volume := by
  have hsumNorm : Summable (fun n : ℤ =>
      ∫ x : Plane, ‖‖modeCoeff (trace g x) n‖ ^ 2‖ ∂volume) := by
    apply hsum.congr
    intro n
    apply integral_congr_ae
    filter_upwards [] with x
    exact (Real.norm_of_nonneg (sq_nonneg ‖modeCoeff (trace g x) n‖)).symm
  rw [integral_tsum_of_summable_integral_norm hcoeff hsumNorm]
  apply integral_congr_ae
  filter_upwards [] with x
  exact trace_parseval g hg x

theorem trace_square_joint_integrable (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) :
    Integrable (fun p : Plane × ℝ => (g (rotate p.2 p.1)) ^ 2)
      (volume.prod (volume.restrict (Set.Ioc 0 period))) := by
  let f : Plane × ℝ → ℝ := fun p => (g (rotate p.2 p.1)) ^ 2
  change Integrable f (volume.prod (volume.restrict (Set.Ioc 0 period)))
  have hgSq : Integrable (fun x : Plane => g x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg.continuous.aestronglyMeasurable).1 hg2
  have hcont : Continuous f := by
    exact (hg.continuous.comp rotate_joint_continuous).pow 2
  have hmeas : AEStronglyMeasurable f
      (volume.prod (volume.restrict (Set.Ioc 0 period))) :=
    hcont.measurable.aestronglyMeasurable
  have hsection (θ : ℝ) : Integrable (fun x : Plane => f (x, θ)) volume := by
    change Integrable (fun x : Plane => (g (rotate θ x)) ^ 2) volume
    exact (rotate_measurePreserving θ).integrable_comp_of_integrable hgSq
  have hnorm (θ : ℝ) :
      ∫ x : Plane, ‖f (x, θ)‖ ∂volume = ∫ x : Plane, g x ^ 2 ∂volume := by
    calc
      ∫ x : Plane, ‖f (x, θ)‖ ∂volume =
          ∫ x : Plane, (g (rotate θ x)) ^ 2 ∂volume := by
        change ∫ x : Plane, ‖(g (rotate θ x)) ^ 2‖ ∂volume = _
        apply integral_congr_ae
        filter_upwards [] with x
        exact Real.norm_of_nonneg (sq_nonneg _)
      _ = ∫ x : Plane, g x ^ 2 ∂volume := by
        exact (rotate_measurePreserving θ).integral_comp
          (rotate_measurableEmbedding θ) (fun x => g x ^ 2)
  have hsecond : Integrable
      (fun θ : ℝ => ∫ x : Plane, ‖f (x, θ)‖ ∂volume)
      (volume.restrict (Set.Ioc 0 period)) := by
    convert (integrable_const (∫ x : Plane, g x ^ 2 ∂volume) :
      Integrable (fun _ : ℝ => ∫ x : Plane, g x ^ 2 ∂volume)
        (volume.restrict (Set.Ioc 0 period))) using 1
    ext θ
    exact hnorm θ
  rw [integrable_prod_iff' hmeas]
  exact ⟨Filter.Eventually.of_forall hsection, hsecond⟩

theorem traceEnergy_integrable (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) : Integrable (traceEnergy g) volume := by
  have hf := trace_square_joint_integrable g hg hg2
  let f : Plane × ℝ → ℝ := fun p => (g (rotate p.2 p.1)) ^ 2
  have hinner : Integrable
      (fun x : Plane => ∫ θ in Set.Ioc 0 period, f (x, θ) ∂volume) volume :=
    hf.integral_prod_left
  have hscaled : Integrable
      (fun x : Plane => (period : ℝ)⁻¹ *
        ∫ θ in Set.Ioc 0 period, f (x, θ) ∂volume) volume := by
    convert hinner.const_mul (period : ℝ)⁻¹ using 1
  exact hscaled.congr (Filter.Eventually.of_forall fun x =>
    (traceEnergy_eq_setIntegral g x).symm)

theorem traceCoeff_square_summable (g : Plane → ℝ) (hg : Continuous g) (x : Plane) :
    Summable (fun n : ℤ => ‖modeCoeff (trace g x) n‖ ^ 2) := by
  have h := AddCircle.hasSum_sq_fourierCoeffOn period_pos (trace_memLp g hg x)
  simpa [modeCoeff] using h.summable

theorem traceCoeff_square_le_energy (g : Plane → ℝ) (hg : Continuous g)
    (x : Plane) (n : ℤ) :
    ‖modeCoeff (trace g x) n‖ ^ 2 ≤ traceEnergy g x := by
  calc
    ‖modeCoeff (trace g x) n‖ ^ 2 ≤
        ∑' k : ℤ, ‖modeCoeff (trace g x) k‖ ^ 2 :=
      (traceCoeff_square_summable g hg x).le_tsum n
        (fun k _ => sq_nonneg ‖modeCoeff (trace g x) k‖)
    _ = traceEnergy g x := trace_parseval g hg x

/-- Rotating a planar L² function and averaging over one full angle period preserves its spatial
energy. This is the concrete rotation/Fubini identity needed to turn the pointwise circle Parseval
statement into plane L² Fourier data. -/
theorem integrated_traceEnergy_eq (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) :
    ∫ x : Plane, traceEnergy g x ∂volume = ∫ x : Plane, g x ^ 2 ∂volume := by
  have hf := trace_square_joint_integrable g hg hg2
  let f : Plane × ℝ → ℝ := fun p => (g (rotate p.2 p.1)) ^ 2
  have htrace (x : Plane) : traceEnergy g x =
      (period : ℝ)⁻¹ * ∫ θ in Set.Ioc 0 period, f (x, θ) ∂volume := by
    simpa [f] using traceEnergy_eq_setIntegral g x
  have hswap :
      ∫ x : Plane, ∫ θ in Set.Ioc 0 period, f (x, θ) ∂volume ∂volume =
        ∫ θ in Set.Ioc 0 period, ∫ x : Plane, f (x, θ) ∂volume ∂volume :=
    integral_integral_swap hf
  have hcomp (θ : ℝ) :
      ∫ x : Plane, f (x, θ) ∂volume = ∫ x : Plane, g x ^ 2 ∂volume := by
    change ∫ x : Plane, (g (rotate θ x)) ^ 2 ∂volume = _
    exact (rotate_measurePreserving θ).integral_comp
      (rotate_measurableEmbedding θ) (fun x => g x ^ 2)
  calc
    ∫ x : Plane, traceEnergy g x ∂volume =
        (period : ℝ)⁻¹ * ∫ x : Plane,
          ∫ θ in Set.Ioc 0 period, f (x, θ) ∂volume ∂volume := by
      simp_rw [htrace]
      rw [integral_const_mul]
    _ = (period : ℝ)⁻¹ *
        ∫ θ in Set.Ioc 0 period, ∫ x : Plane, f (x, θ) ∂volume ∂volume := by
      rw [hswap]
    _ = (period : ℝ)⁻¹ *
        ∫ θ in Set.Ioc 0 period, ∫ x : Plane, g x ^ 2 ∂volume ∂volume := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with θ
      exact hcomp θ
    _ = ∫ x : Plane, g x ^ 2 ∂volume := by
      rw [← intervalIntegral.integral_of_le period_pos.le]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [ne_of_gt period_pos]

def orbitVelocity (θ : ℝ) (x : Plane) : Plane := fun i =>
  if i = 0 then -rotate θ x 1 else rotate θ x 0

theorem orbit_hasDerivAt (x : Plane) (θ : ℝ) :
    HasDerivAt (fun t => rotate t x) (orbitVelocity θ x) θ := by
  apply (hasDerivAt_pi).2
  intro i
  fin_cases i
  · change HasDerivAt (fun t => rotate t x (0 : Fin 2))
        (orbitVelocity θ x (0 : Fin 2)) θ
    have heq : (fun t => rotate t x 0) =
        fun t => Real.cos t * x 0 - Real.sin t * x 1 := by
      funext t
      exact (rotate_coordinates t x).1
    rw [heq]
    have hd := ((Real.hasDerivAt_cos θ).mul_const (x 0)).sub
      ((Real.hasDerivAt_sin θ).mul_const (x 1))
    convert hd using 1
    simp [orbitVelocity, (rotate_coordinates θ x).2]
    ring
  · change HasDerivAt (fun t => rotate t x (1 : Fin 2))
        (orbitVelocity θ x (1 : Fin 2)) θ
    have heq : (fun t => rotate t x 1) =
        fun t => Real.sin t * x 0 + Real.cos t * x 1 := by
      funext t
      exact (rotate_coordinates t x).2
    rw [heq]
    have hd := ((Real.hasDerivAt_sin θ).mul_const (x 0)).add
      ((Real.hasDerivAt_cos θ).mul_const (x 1))
    convert hd using 1
    simp [orbitVelocity, (rotate_coordinates θ x).1]
    ring

theorem trace_hasDerivAt (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (x : Plane) (θ : ℝ) :
    HasDerivAt (trace g x) (Velocity.rot 0 1 g (rotate θ x) : ℂ) θ := by
  have hcomp := (hg.differentiable (by simp) (rotate θ x)).hasFDerivAt.comp θ
    (orbit_hasDerivAt x θ).hasFDerivAt
  have hv : fderiv ℝ g (rotate θ x) (orbitVelocity θ x) =
      Velocity.rot 0 1 g (rotate θ x) := by
    have hlin (v : Plane) : fderiv ℝ g (rotate θ x) v =
        v 0 * Velocity.D 0 g (rotate θ x) + v 1 * Velocity.D 1 g (rotate θ x) := by
      have heq : v = v 0 • Velocity.e 0 + v 1 • Velocity.e 1 := by
        ext i
        fin_cases i <;> simp [Velocity.e]
      rw [heq]
      simp [Velocity.D, Velocity.e]
    rw [hlin]
    simp [orbitVelocity, Velocity.rot, (rotate_coordinates θ x).1,
      (rotate_coordinates θ x).2]
    ring
  have hreal : HasDerivAt (fun t => g (rotate t x))
      (Velocity.rot 0 1 g (rotate θ x)) θ := by
    convert hcomp.hasDerivAt using 1 <;> simp [Function.comp_def, hv]
  unfold trace
  convert hreal.ofReal_comp using 1

def spinTrace (g : Plane → ℝ) (x : Plane) (θ : ℝ) : ℂ :=
  Velocity.rot 0 1 g (rotate θ x)

theorem spinTrace_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    Continuous (spinTrace g x) := by
  unfold spinTrace
  exact Complex.continuous_ofReal.comp
    ((Velocity.smooth_rot 0 1 hg).continuous.comp (orbit_continuous x))

/-- Fourier coefficients turn an angular derivative into multiplication by `i n`.
The boundary condition is stated explicitly so this applies to periodic traces. -/
theorem modeCoeff_deriv (f f' : ℝ → ℂ) (n : ℤ) (hn : n ≠ 0)
    (hf : ContinuousOn f (Set.Icc 0 period))
    (hderiv : ∀ θ ∈ Set.Ioo 0 period, HasDerivAt f (f' θ) θ)
    (hInt : IntervalIntegrable f' volume 0 period)
    (hperiod : f period = f 0) :
    modeCoeff f' n = Complex.I * (n : ℂ) * modeCoeff f n := by
  have hpos := period_pos
  have hfU : ContinuousOn f (Set.uIcc 0 period) := by
    simpa [Set.uIcc_of_le hpos.le] using hf
  have hd' : ∀ θ ∈ Set.Ioo (min 0 period) (max 0 period),
      HasDerivAt f (f' θ) θ := by
    simpa [min_eq_left hpos.le, max_eq_right hpos.le] using hderiv
  have hc := AddCircle.fourierCoeffOn_of_hasDerivAt_Ioo
    (a := (0 : ℝ)) (b := period) hpos hn hfU hd' hInt
  dsimp [modeCoeff] at hc
  rw [hperiod, sub_self] at hc
  simp only [zero_sub, mul_zero] at hc
  have hT : (period : ℂ) = 2 * Real.pi := by simp [period]
  rw [hT] at hc
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hform : modeCoeff f n =
      (1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))) *
        (-2 * (Real.pi : ℂ) * modeCoeff f' n) := by
    simpa [modeCoeff, period] using hc
  change modeCoeff f' n = Complex.I * (n : ℂ) * modeCoeff f n
  rw [hform]
  field_simp [hn, hp]

/-- On actual smooth planar functions, the circle Fourier coefficient of the rotation generator
is the integer frequency times the coefficient. -/
theorem trace_spinCoeff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (x : Plane) (n : ℤ)
    (hn : n ≠ 0) :
    modeCoeff (spinTrace g x) n = Complex.I * (n : ℂ) * modeCoeff (trace g x) n := by
  apply modeCoeff_deriv
  · exact hn
  · exact (trace_continuous g hg.continuous x).continuousOn.mono (Set.subset_univ _)
  · intro θ hθ
    exact trace_hasDerivAt g hg x θ
  · exact (spinTrace_continuous g hg x).intervalIntegrable 0 period
  · exact trace_periodic g x

theorem trace_spinCoeff_zero (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    modeCoeff (spinTrace g x) 0 = 0 := by
  have hfund : ∫ θ in (0 : ℝ)..period, spinTrace g x θ =
      trace g x period - trace g x 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := period) (f := trace g x) (f' := spinTrace g x)
      (fun θ _ => trace_hasDerivAt g hg x θ)
      (show IntervalIntegrable (spinTrace g x) volume 0 period from
        (spinTrace_continuous g hg x).intervalIntegrable 0 period)
  calc
    modeCoeff (spinTrace g x) 0 =
        (period : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..period, spinTrace g x θ := by
      rw [modeCoeff_eq_interval]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ hθ
      simp
    _ = 0 := by rw [hfund, trace_periodic]; simp

theorem trace_spinCoeff_all (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (x : Plane) (n : ℤ) :
    modeCoeff (spinTrace g x) n = Complex.I * (n : ℂ) * modeCoeff (trace g x) n := by
  by_cases hn : n = 0
  · subst n
    rw [trace_spinCoeff_zero g hg x]
    simp
  · exact trace_spinCoeff g hg x n hn

theorem fourierKernel_shift (n : ℤ) (θ : ℝ) :
    AddCircle.fourier (-n) (θ : AddCircle period) * Complex.exp (-Complex.I * θ) =
      AddCircle.fourier (-(n + 1)) (θ : AddCircle period) := by
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, ← Complex.exp_add]
  congr 1
  have hT : (period : ℂ) = 2 * Real.pi := by simp [period]
  rw [hT]
  field_simp [Real.pi_ne_zero]
  push_cast
  ring

/-- Multiplying an orbit trace by `exp(-iθ)` shifts its integer Fourier index by one. -/
theorem modeCoeff_mul_exp_neg (f : ℝ → ℂ) (n : ℤ) :
    modeCoeff (fun θ => Complex.exp (-Complex.I * θ) * f θ) n = modeCoeff f (n + 1) := by
  calc
    modeCoeff (fun θ => Complex.exp (-Complex.I * θ) * f θ) n =
        (period : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..period,
          AddCircle.fourier (-n) (θ : AddCircle period) •
            (Complex.exp (-Complex.I * θ) * f θ) := by
      exact modeCoeff_eq_interval _ _
    _ = (period : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..period,
          AddCircle.fourier (-(n + 1)) (θ : AddCircle period) • f θ := by
      apply congrArg (fun z : ℂ => (period : ℝ)⁻¹ • z)
      apply intervalIntegral.integral_congr
      intro θ hθ
      change AddCircle.fourier (-n) (θ : AddCircle period) •
            (Complex.exp (-Complex.I * θ) * f θ) =
          AddCircle.fourier (-(n + 1)) (θ : AddCircle period) • f θ
      rw [smul_eq_mul, smul_eq_mul]
      calc
        _ = (AddCircle.fourier (-n) (θ : AddCircle period) *
              Complex.exp (-Complex.I * θ)) * f θ := by ring
        _ = _ := by rw [fourierKernel_shift]
    _ = modeCoeff f (n + 1) := by
      exact (modeCoeff_eq_interval f (n + 1)).symm

/-- Multiplication by `exp(iθ)` shifts the coefficient in the opposite direction. -/
theorem modeCoeff_mul_exp_pos (f : ℝ → ℂ) (n : ℤ) :
    modeCoeff (fun θ => Complex.exp (Complex.I * θ) * f θ) n = modeCoeff f (n - 1) := by
  have hker (θ : ℝ) :
      AddCircle.fourier (-n) (θ : AddCircle period) * Complex.exp (Complex.I * θ) =
        AddCircle.fourier (-(n - 1)) (θ : AddCircle period) := by
    rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, ← Complex.exp_add]
    congr 1
    have hT : (period : ℂ) = 2 * Real.pi := by simp [period]
    rw [hT]
    field_simp [Real.pi_ne_zero]
    push_cast
    ring
  calc
    modeCoeff (fun θ => Complex.exp (Complex.I * θ) * f θ) n =
        (period : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..period,
          AddCircle.fourier (-n) (θ : AddCircle period) •
            (Complex.exp (Complex.I * θ) * f θ) := by
      exact modeCoeff_eq_interval _ _
    _ = (period : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..period,
          AddCircle.fourier (-(n - 1)) (θ : AddCircle period) • f θ := by
      apply congrArg (fun z : ℂ => (period : ℝ)⁻¹ • z)
      apply intervalIntegral.integral_congr
      intro θ hθ
      change AddCircle.fourier (-n) (θ : AddCircle period) •
            (Complex.exp (Complex.I * θ) * f θ) =
          AddCircle.fourier (-(n - 1)) (θ : AddCircle period) • f θ
      rw [smul_eq_mul, smul_eq_mul]
      calc
        _ = (AddCircle.fourier (-n) (θ : AddCircle period) *
              Complex.exp (Complex.I * θ)) * f θ := by ring
        _ = _ := by rw [hker]
    _ = modeCoeff f (n - 1) := by
      exact (modeCoeff_eq_interval f (n - 1)).symm

theorem rotate_hasFDerivAt (θ : ℝ) (x : Plane) :
    HasFDerivAt (rotate θ) (LinearMap.toContinuousLinearMap ((rotateMatrix θ).mulVecLin)) x := by
  have h := (LinearMap.toContinuousLinearMap ((rotateMatrix θ).mulVecLin)).hasFDerivAt (x := x)
  convert h using 1
  exact funext fun y => rotate_eq_matrix θ y

theorem rotateComp_fderiv (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (θ : ℝ) (x : Plane) :
    fderiv ℝ (fun y => g (rotate θ y)) x =
      (fderiv ℝ g (rotate θ x)).comp
        (LinearMap.toContinuousLinearMap ((rotateMatrix θ).mulVecLin)) := by
  exact ((hg.differentiable (by simp) (rotate θ x)).hasFDerivAt.comp x
    (rotate_hasFDerivAt θ x)).fderiv

theorem rotateMatrix_e_zero (θ : ℝ) :
    (rotateMatrix θ).mulVec (Velocity.e 0) =
      Real.cos θ • Velocity.e 0 + Real.sin θ • Velocity.e 1 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, rotateMatrix, Velocity.e]

theorem rotateMatrix_e_one (θ : ℝ) :
    (rotateMatrix θ).mulVec (Velocity.e 1) =
      -Real.sin θ • Velocity.e 0 + Real.cos θ • Velocity.e 1 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, rotateMatrix, Velocity.e]

theorem rotateComp_D_zero (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (θ : ℝ) (x : Plane) :
    Velocity.D 0 (fun y => g (rotate θ y)) x =
      Real.cos θ * Velocity.D 0 g (rotate θ x) +
        Real.sin θ * Velocity.D 1 g (rotate θ x) := by
  rw [Velocity.D, rotateComp_fderiv g hg θ x]
  change (fderiv ℝ g (rotate θ x)) ((rotateMatrix θ).mulVec (Velocity.e 0)) = _
  rw [rotateMatrix_e_zero]
  simp [Velocity.D]

theorem rotateComp_D_one (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (θ : ℝ) (x : Plane) :
    Velocity.D 1 (fun y => g (rotate θ y)) x =
      -Real.sin θ * Velocity.D 0 g (rotate θ x) +
        Real.cos θ * Velocity.D 1 g (rotate θ x) := by
  rw [Velocity.D, rotateComp_fderiv g hg θ x]
  change (fderiv ℝ g (rotate θ x)) ((rotateMatrix θ).mulVec (Velocity.e 1)) = _
  rw [rotateMatrix_e_one]
  simp [Velocity.D]

theorem rotate_joint_contDiff :
    ContDiff ℝ ∞ (fun p : Plane × ℝ => rotate p.2 p.1) := by
  apply contDiff_pi'
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : Plane × ℝ => rotate p.2 p.1 0)
    rw [show (fun p : Plane × ℝ => rotate p.2 p.1 0) =
        fun p => Real.cos p.2 * p.1 0 - Real.sin p.2 * p.1 1 by
        funext p
        exact (rotate_coordinates p.2 p.1).1]
    fun_prop
  · change ContDiff ℝ ∞ (fun p : Plane × ℝ => rotate p.2 p.1 1)
    rw [show (fun p : Plane × ℝ => rotate p.2 p.1 1) =
        fun p => Real.sin p.2 * p.1 0 + Real.cos p.2 * p.1 1 by
        funext p
        exact (rotate_coordinates p.2 p.1).2]
    fun_prop

theorem rotate_fixed_contDiff (θ : ℝ) :
    ContDiff ℝ ∞ (fun x : Plane => rotate θ x) := by
  apply contDiff_pi'
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : Plane => rotate θ x 0)
    rw [show (fun x : Plane => rotate θ x 0) =
        fun x => Real.cos θ * x 0 - Real.sin θ * x 1 by
        funext x
        exact (rotate_coordinates θ x).1]
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Plane => rotate θ x 1)
    rw [show (fun x : Plane => rotate θ x 1) =
        fun x => Real.sin θ * x 0 + Real.cos θ * x 1 by
        funext x
        exact (rotate_coordinates θ x).2]
    fun_prop

theorem trace_joint_contDiff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : Plane × ℝ => (g (rotate p.2 p.1) : ℂ)) := by
  exact (Complex.ofRealCLM.contDiff.comp (hg.comp rotate_joint_contDiff))

def modeKernel (n : ℤ) (θ : ℝ) : ℂ := AddCircle.fourier (-n) (θ : AddCircle period)

theorem modeKernel_contDiff (n : ℤ) : ContDiff ℝ ∞ (modeKernel n) := by
  rw [show modeKernel n = fun θ : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) / period) by
    funext θ
    exact AddCircle.fourier_coe_apply]
  have hcast : ContDiff ℝ ∞ (fun θ : ℝ => (θ : ℂ)) := Complex.ofRealCLM.contDiff
  have harg : ContDiff ℝ ∞ (fun θ : ℝ =>
      2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) / period) := by
    fun_prop
  exact Complex.contDiff_exp.comp harg

def modeIntegrand (g : Plane → ℝ) (n : ℤ) (x : Plane) (θ : ℝ) : ℂ :=
  modeKernel n θ * (g (rotate θ x) : ℂ)

theorem modeIntegrand_joint_contDiff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    ContDiff ℝ ∞ (fun p : Plane × ℝ => modeIntegrand g n p.1 p.2) := by
  exact ((modeKernel_contDiff n).comp contDiff_snd).mul (trace_joint_contDiff g hg)

theorem modeCoeff_eq_setIntegral (f : ℝ → ℂ) (n : ℤ) :
    modeCoeff f n = (period : ℝ)⁻¹ • ∫ θ in Set.Ioc 0 period,
      AddCircle.fourier (-n) (θ : AddCircle period) • f θ := by
  rw [modeCoeff_eq_interval]
  rw [intervalIntegral.integral_of_le period_pos.le]

theorem modeCoeff_add {f h : ℝ → ℂ} (hf : Continuous f) (hh : Continuous h) (n : ℤ) :
    modeCoeff (fun θ => f θ + h θ) n = modeCoeff f n + modeCoeff h n := by
  have hfInt : Integrable
      (fun θ : ℝ => AddCircle.fourier (-n) (θ : AddCircle period) • f θ)
      (volume.restrict (Set.Ioc 0 period)) := by
    have hc : Continuous (fun θ : ℝ =>
        AddCircle.fourier (-n) (θ : AddCircle period) • f θ) :=
      (modeKernel_contDiff n).continuous.smul hf
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hhInt : Integrable
      (fun θ : ℝ => AddCircle.fourier (-n) (θ : AddCircle period) • h θ)
      (volume.restrict (Set.Ioc 0 period)) := by
    have hc : Continuous (fun θ : ℝ =>
        AddCircle.fourier (-n) (θ : AddCircle period) • h θ) :=
      (modeKernel_contDiff n).continuous.smul hh
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  rw [modeCoeff_eq_setIntegral, modeCoeff_eq_setIntegral, modeCoeff_eq_setIntegral]
  simp_rw [smul_add, integral_add hfInt hhInt]
  rw [smul_add]

theorem modeCoeff_const_mul (f : ℝ → ℂ) (c : ℂ) (n : ℤ) :
    modeCoeff (fun θ => c * f θ) n = c * modeCoeff f n := by
  exact AddCircle.fourierCoeffOn_const_mul f c n period_pos

theorem modeCoeff_add_const_mul {f h : ℝ → ℂ} (hf : Continuous f) (hh : Continuous h)
    (c : ℂ) (n : ℤ) :
    modeCoeff (fun θ => f θ + c * h θ) n =
      modeCoeff f n + c * modeCoeff h n := by
  calc
    modeCoeff (fun θ => f θ + c * h θ) n =
        modeCoeff f n + modeCoeff (fun θ => c * h θ) n :=
      modeCoeff_add hf (continuous_const.mul hh) n
    _ = modeCoeff f n + c * modeCoeff h n := by
      rw [modeCoeff_const_mul]

def coeffField (g : Plane → ℝ) (n : ℤ) (x : Plane) : ℂ :=
  modeCoeff (trace g x) n

theorem coeffField_eq_integral (g : Plane → ℝ) (n : ℤ) (x : Plane) :
    coeffField g n x = (period : ℝ)⁻¹ • ∫ θ in Set.Ioc 0 period,
      modeIntegrand g n x θ ∂volume := by
  rw [coeffField, modeCoeff_eq_setIntegral]
  simp [modeIntegrand, modeKernel, trace, smul_eq_mul]

theorem coeffField_hasFDerivAt (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    HasFDerivAt (coeffField g n)
      ((period : ℝ)⁻¹ • ∫ θ in Set.Ioc 0 period,
        fderiv ℝ (fun y => modeIntegrand g n y θ) x ∂volume) x := by
  have hμ : volume (Set.Ioc 0 period) ≠ ⊤ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono Set.Ioc_subset_Icc_self)
  have hglobal : ContDiff ℝ 1 (fun p : Plane × ℝ => modeIntegrand g n p.1 p.2) :=
    (modeIntegrand_joint_contDiff g hg n).of_le (by simp)
  have hF : ContDiffOn ℝ 1 (Function.uncurry (modeIntegrand g n))
      (Set.univ ×ˢ Set.Icc 0 period) := by
    exact hglobal.contDiffOn.mono (Set.subset_univ _)
  have hInt : HasFDerivAt
      (fun y => ∫ θ in Set.Ioc 0 period, modeIntegrand g n y θ ∂volume)
      (∫ θ in Set.Ioc 0 period,
        fderiv ℝ (fun y => modeIntegrand g n y θ) x ∂volume) x :=
    hasFDerivAt_integral_of_contDiffOn
      (μ := volume) (f := modeIntegrand g n) (x₀ := x) (u := Set.univ)
      (by simp) isCompact_Icc hμ Set.Ioc_subset_Icc_self hF
  have hscaled := hInt.const_smul (period : ℝ)⁻¹
  have hfun : (fun y => (period : ℝ)⁻¹ •
      ∫ θ in Set.Ioc 0 period, modeIntegrand g n y θ ∂volume) = coeffField g n := by
    funext y
    exact (coeffField_eq_integral g n y).symm
  have hscaled' : HasFDerivAt
      (fun y => (period : ℝ)⁻¹ •
        ∫ θ in Set.Ioc 0 period, modeIntegrand g n y θ ∂volume)
      ((period : ℝ)⁻¹ • ∫ θ in Set.Ioc 0 period,
        fderiv ℝ (fun y => modeIntegrand g n y θ) x ∂volume) x := by
    convert hscaled using 1
  rw [hfun] at hscaled'
  exact hscaled'

theorem modeIntegrand_fderiv_apply (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) (θ : ℝ) (i : Fin 2) :
    fderiv ℝ (fun y => modeIntegrand g n y θ) x (Velocity.e i) =
      modeKernel n θ * (Velocity.D i (fun y => g (rotate θ y)) x : ℂ) := by
  have hrot : ContDiff ℝ ∞ (fun y : Plane => g (rotate θ y)) :=
    hg.comp (rotate_fixed_contDiff θ)
  have hcast : HasFDerivAt (fun y : Plane => (g (rotate θ y) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun y : Plane => g (rotate θ y)) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hrot.differentiable (by simp) x).hasFDerivAt
  have hmul := hcast.const_mul (modeKernel n θ)
  have hfun : (fun y => modeIntegrand g n y θ) =
      (fun y => modeKernel n θ * (g (rotate θ y) : ℂ)) := by
    funext y
    rfl
  rw [hfun, hmul.fderiv]
  simp [Velocity.D]

theorem modeIntegrand_slice_fderiv_eq (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) (θ : ℝ) :
    fderiv ℝ (fun y => modeIntegrand g n y θ) x =
      (fderiv ℝ (fun p : Plane × ℝ => modeIntegrand g n p.1 p.2) (x, θ)).comp
        (ContinuousLinearMap.inl ℝ Plane ℝ) := by
  let F : Plane × ℝ → ℂ := fun p => modeIntegrand g n p.1 p.2
  have hF : ContDiff ℝ ∞ F := modeIntegrand_joint_contDiff g hg n
  have hcomp := (hF.differentiable (by simp) (x, θ)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left x θ)
  have hslice : HasFDerivAt (fun y : Plane => modeIntegrand g n y θ)
      ((fderiv ℝ F (x, θ)).comp (ContinuousLinearMap.inl ℝ Plane ℝ)) x := by
    convert hcomp using 1
    rfl
  exact hslice.fderiv

theorem modeIntegrand_slice_fderiv_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    Continuous (fun θ : ℝ => fderiv ℝ (fun y => modeIntegrand g n y θ) x) := by
  have hF : ContDiff ℝ ∞ (fun p : Plane × ℝ => modeIntegrand g n p.1 p.2) :=
    modeIntegrand_joint_contDiff g hg n
  have hdf : ContDiff ℝ ∞ (fun p : Plane × ℝ =>
      fderiv ℝ (fun q : Plane × ℝ => modeIntegrand g n q.1 q.2) p) :=
    hF.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))
  have hbase : Continuous (fun θ : ℝ => (x, θ)) := continuous_const.prodMk continuous_id
  have hcomp : Continuous (fun θ : ℝ =>
      (fderiv ℝ (fun q : Plane × ℝ => modeIntegrand g n q.1 q.2) (x, θ)).comp
        (ContinuousLinearMap.inl ℝ Plane ℝ)) := by
    fun_prop
  apply hcomp.congr
  intro θ
  exact (modeIntegrand_slice_fderiv_eq g hg n x θ).symm

theorem coeffField_D_coeff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) (i : Fin 2) :
    fderiv ℝ (coeffField g n) x (Velocity.e i) =
      modeCoeff (fun θ => (Velocity.D i (fun y => g (rotate θ y)) x : ℂ)) n := by
  have hDInt : Integrable
      (fun θ : ℝ => fderiv ℝ (fun y => modeIntegrand g n y θ) x)
      (volume.restrict (Set.Ioc 0 period)) := by
    have hcont := modeIntegrand_slice_fderiv_continuous g hg n x
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  calc
    fderiv ℝ (coeffField g n) x (Velocity.e i) =
        (period : ℝ)⁻¹ • ∫ θ in Set.Ioc 0 period,
          modeKernel n θ *
            (Velocity.D i (fun y => g (rotate θ y)) x : ℂ) ∂volume := by
      rw [(coeffField_hasFDerivAt g hg n x).fderiv]
      rw [smul_apply, ContinuousLinearMap.integral_apply hDInt (Velocity.e i)]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with θ
      exact modeIntegrand_fderiv_apply g hg n x θ i
    _ = modeCoeff (fun θ => (Velocity.D i (fun y => g (rotate θ y)) x : ℂ)) n := by
      rw [modeCoeff_eq_setIntegral]
      rfl

theorem coeffField_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    Continuous (coeffField g n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (coeffField_hasFDerivAt g hg n x).continuousAt

theorem coeffField_square_integrable (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) (n : ℤ) :
    Integrable (fun x : Plane => ‖coeffField g n x‖ ^ 2) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : Plane => ‖coeffField g n x‖ ^ 2) volume :=
    ((coeffField_continuous g hg n).norm.pow 2).aestronglyMeasurable
  apply (traceEnergy_integrable g hg hg2).mono' hmeas
  filter_upwards [] with x
  simpa [coeffField] using traceCoeff_square_le_energy g hg.continuous x n

theorem coeffField_masses_summable (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) :
    Summable (fun n : ℤ => ∫ x : Plane, ‖coeffField g n x‖ ^ 2 ∂volume) := by
  have henergy := traceEnergy_integrable g hg hg2
  have hpoint (x : Plane) : Summable (fun n : ℤ => ‖coeffField g n x‖ ^ 2) := by
    simpa [coeffField] using traceCoeff_square_summable g hg.continuous x
  apply summable_of_sum_le (fun n =>
    integral_nonneg (fun x => sq_nonneg ‖coeffField g n x‖))
  intro s
  calc
    ∑ n ∈ s, ∫ x : Plane, ‖coeffField g n x‖ ^ 2 ∂volume =
        ∫ x : Plane, ∑ n ∈ s, ‖coeffField g n x‖ ^ 2 ∂volume := by
      symm
      apply integral_finsetSum
      intro n hn
      exact coeffField_square_integrable g hg hg2 n
    _ ≤ ∫ x : Plane, traceEnergy g x ∂volume := by
      apply integral_mono_ae
      · exact integrable_finsetSum s (fun n hn => coeffField_square_integrable g hg hg2 n)
      · exact henergy
      · filter_upwards [] with x
        calc
          ∑ n ∈ s, ‖coeffField g n x‖ ^ 2 ≤
              ∑' n : ℤ, ‖coeffField g n x‖ ^ 2 :=
            (hpoint x).sum_le_tsum s (fun n _ => sq_nonneg ‖coeffField g n x‖)
          _ = traceEnergy g x := by
            simpa [coeffField, traceEnergy] using trace_parseval g hg.continuous x

theorem integrated_coeffField_parseval (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) :
    ∑' n : ℤ, ∫ x : Plane, ‖coeffField g n x‖ ^ 2 ∂volume =
      ∫ x : Plane, g x ^ 2 ∂volume := by
  calc
    ∑' n : ℤ, ∫ x : Plane, ‖coeffField g n x‖ ^ 2 ∂volume =
        ∫ x : Plane, traceEnergy g x ∂volume := by
      apply integrated_trace_parseval g hg.continuous
      · intro n
        exact coeffField_square_integrable g hg hg2 n
      · exact coeffField_masses_summable g hg hg2
    _ = ∫ x : Plane, g x ^ 2 ∂volume := integrated_traceEnergy_eq g hg hg2

/-- Complex-valued orbit trace, used for the first-order Wirtinger derivatives. -/
def complexTrace (g : Plane → ℂ) (x : Plane) (θ : ℝ) : ℂ := g (rotate θ x)

theorem complexTrace_continuous (g : Plane → ℂ) (hg : Continuous g) (x : Plane) :
    Continuous (complexTrace g x) := hg.comp (orbit_continuous x)

theorem complexTrace_memLp (g : Plane → ℂ) (hg : Continuous g) (x : Plane) :
    MemLp (complexTrace g x) 2 (volume.restrict (Set.Ioc 0 period)) := by
  have hcont := complexTrace_continuous g hg x
  have hmeas : AEStronglyMeasurable (complexTrace g x)
      (volume.restrict (Set.Ioc 0 period)) := hcont.measurable.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  have hsquare : Continuous (fun θ => ‖complexTrace g x θ‖ ^ 2) := hcont.norm.pow 2
  exact (hsquare.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Set.Ioc_subset_Icc_self

theorem complexTrace_parseval (g : Plane → ℂ) (hg : Continuous g) (x : Plane) :
    ∑' n : ℤ, ‖modeCoeff (complexTrace g x) n‖ ^ 2 =
      (period)⁻¹ * ∫ θ in (0 : ℝ)..period, ‖complexTrace g x θ‖ ^ 2 := by
  simpa [modeCoeff, period, smul_eq_mul] using
    AddCircle.tsum_sq_fourierCoeffOn (a := (0 : ℝ)) (b := period)
      period_pos (complexTrace_memLp g hg x)

def complexTraceEnergy (g : Plane → ℂ) (x : Plane) : ℝ :=
  (period : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..period, ‖complexTrace g x θ‖ ^ 2

theorem complexTraceEnergy_eq_setIntegral (g : Plane → ℂ) (x : Plane) :
    complexTraceEnergy g x = (period : ℝ)⁻¹ *
      ∫ θ in Set.Ioc 0 period, ‖g (rotate θ x)‖ ^ 2 ∂volume := by
  rw [complexTraceEnergy, intervalIntegral.integral_of_le period_pos.le]
  rfl

theorem complexTrace_square_joint_integrable (g : Plane → ℂ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) :
    Integrable (fun p : Plane × ℝ => ‖g (rotate p.2 p.1)‖ ^ 2)
      (volume.prod (volume.restrict (Set.Ioc 0 period))) := by
  let f : Plane × ℝ → ℝ := fun p => ‖g (rotate p.2 p.1)‖ ^ 2
  have hgSq : Integrable (fun x : Plane => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg.continuous.aestronglyMeasurable).1 hg2
  have hcont : Continuous f := by
    exact (hg.continuous.comp rotate_joint_continuous).norm.pow 2
  have hmeas : AEStronglyMeasurable f
      (volume.prod (volume.restrict (Set.Ioc 0 period))) := hcont.measurable.aestronglyMeasurable
  have hsection (θ : ℝ) : Integrable (fun x : Plane => f (x, θ)) volume := by
    change Integrable (fun x : Plane => ‖g (rotate θ x)‖ ^ 2) volume
    exact (rotate_measurePreserving θ).integrable_comp_of_integrable hgSq
  have hnorm (θ : ℝ) :
      ∫ x : Plane, ‖f (x, θ)‖ ∂volume = ∫ x : Plane, ‖g x‖ ^ 2 ∂volume := by
    calc
      ∫ x : Plane, ‖f (x, θ)‖ ∂volume =
          ∫ x : Plane, ‖g (rotate θ x)‖ ^ 2 ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact Real.norm_of_nonneg (sq_nonneg _)
      _ = ∫ x : Plane, ‖g x‖ ^ 2 ∂volume := by
        exact (rotate_measurePreserving θ).integral_comp
          (rotate_measurableEmbedding θ) (fun x => ‖g x‖ ^ 2)
  have hsecond : Integrable
      (fun θ : ℝ => ∫ x : Plane, ‖f (x, θ)‖ ∂volume)
      (volume.restrict (Set.Ioc 0 period)) := by
    convert (integrable_const (∫ x : Plane, ‖g x‖ ^ 2 ∂volume) :
      Integrable (fun _ : ℝ => ∫ x : Plane, ‖g x‖ ^ 2 ∂volume)
        (volume.restrict (Set.Ioc 0 period))) using 1
    ext θ
    exact hnorm θ
  rw [integrable_prod_iff' hmeas]
  exact ⟨Filter.Eventually.of_forall hsection, hsecond⟩

theorem complexTraceEnergy_integrable (g : Plane → ℂ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) : Integrable (complexTraceEnergy g) volume := by
  have hf := complexTrace_square_joint_integrable g hg hg2
  let f : Plane × ℝ → ℝ := fun p => ‖g (rotate p.2 p.1)‖ ^ 2
  have hinner : Integrable
      (fun x : Plane => ∫ θ in Set.Ioc 0 period, f (x, θ) ∂volume) volume := hf.integral_prod_left
  have hscaled : Integrable
      (fun x : Plane => (period : ℝ)⁻¹ *
        ∫ θ in Set.Ioc 0 period, f (x, θ) ∂volume) volume := by
    convert hinner.const_mul (period : ℝ)⁻¹ using 1
  exact hscaled.congr (Filter.Eventually.of_forall fun x =>
    (complexTraceEnergy_eq_setIntegral g x).symm)

def complexCoeffField (g : Plane → ℂ) (n : ℤ) (x : Plane) : ℂ :=
  modeCoeff (complexTrace g x) n

theorem complexCoeffField_square_le_energy (g : Plane → ℂ) (hg : Continuous g)
    (x : Plane) (n : ℤ) :
    ‖complexCoeffField g n x‖ ^ 2 ≤ complexTraceEnergy g x := by
  calc
    ‖complexCoeffField g n x‖ ^ 2 ≤
        ∑' k : ℤ, ‖modeCoeff (complexTrace g x) k‖ ^ 2 := by
      have hs := (AddCircle.hasSum_sq_fourierCoeffOn period_pos
        (complexTrace_memLp g hg x)).summable
      exact hs.le_tsum n (fun k _ => sq_nonneg _)
    _ = complexTraceEnergy g x := complexTrace_parseval g hg x

theorem complexCoeffField_continuous (g : Plane → ℂ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    Continuous (complexCoeffField g n) := by
  let gr : Plane → ℝ := fun x => (g x).re
  let gi : Plane → ℝ := fun x => (g x).im
  have hgr : ContDiff ℝ ∞ gr := by
    exact Complex.reCLM.contDiff.comp hg
  have hgi : ContDiff ℝ ∞ gi := by
    exact Complex.imCLM.contDiff.comp hg
  have hrepr (x : Plane) : complexCoeffField g n x =
      coeffField gr n x + Complex.I * coeffField gi n x := by
    change modeCoeff (complexTrace g x) n = _
    have htrace : complexTrace g x = fun θ => trace gr x θ + Complex.I * trace gi x θ := by
      funext θ
      change g (rotate θ x) =
        (g (rotate θ x)).re + Complex.I * (g (rotate θ x)).im
      rw [Complex.ext_iff]
      constructor <;> simp
    rw [htrace]
    exact modeCoeff_add_const_mul (trace_continuous gr hgr.continuous x)
      (trace_continuous gi hgi.continuous x) Complex.I n
  have hcont (x : Plane) : ContinuousAt (complexCoeffField g n) x := by
    have heq : complexCoeffField g n = fun x =>
        coeffField gr n x + Complex.I * coeffField gi n x := funext hrepr
    rw [heq]
    exact (coeffField_continuous gr hgr n).continuousAt.add
      ((continuousAt_const.mul (coeffField_continuous gi hgi n).continuousAt))
  exact continuous_iff_continuousAt.mpr hcont

theorem complexCoeffField_square_integrable (g : Plane → ℂ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) (n : ℤ) :
    Integrable (fun x : Plane => ‖complexCoeffField g n x‖ ^ 2) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : Plane => ‖complexCoeffField g n x‖ ^ 2) volume :=
    ((complexCoeffField_continuous g hg n).norm.pow 2).aestronglyMeasurable
  apply (complexTraceEnergy_integrable g hg hg2).mono' hmeas
  filter_upwards [] with x
  have hsq : 0 ≤ ‖complexCoeffField g n x‖ ^ 2 := sq_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hsq] using
    complexCoeffField_square_le_energy g hg.continuous x n

theorem complexCoeffField_masses_summable (g : Plane → ℂ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) :
    Summable (fun n : ℤ => ∫ x : Plane, ‖complexCoeffField g n x‖ ^ 2 ∂volume) := by
  have henergy := complexTraceEnergy_integrable g hg hg2
  have hpoint (x : Plane) : Summable (fun n : ℤ => ‖complexCoeffField g n x‖ ^ 2) := by
    simpa only [complexCoeffField, modeCoeff] using
      (AddCircle.hasSum_sq_fourierCoeffOn period_pos (complexTrace_memLp g hg.continuous x)).summable
  apply summable_of_sum_le (fun n => integral_nonneg (fun x => sq_nonneg _))
  intro s
  calc
    ∑ n ∈ s, ∫ x : Plane, ‖complexCoeffField g n x‖ ^ 2 ∂volume =
        ∫ x : Plane, ∑ n ∈ s, ‖complexCoeffField g n x‖ ^ 2 ∂volume := by
      symm
      apply integral_finsetSum
      intro n hn
      exact complexCoeffField_square_integrable g hg hg2 n
    _ ≤ ∫ x : Plane, complexTraceEnergy g x ∂volume := by
      apply integral_mono_ae
      · exact integrable_finsetSum s
          (fun n hn => complexCoeffField_square_integrable g hg hg2 n)
      · exact henergy
      · filter_upwards [] with x
        calc
          ∑ n ∈ s, ‖complexCoeffField g n x‖ ^ 2 ≤
              ∑' n : ℤ, ‖complexCoeffField g n x‖ ^ 2 :=
            (hpoint x).sum_le_tsum s (fun n _ => sq_nonneg _)
          _ = complexTraceEnergy g x := complexTrace_parseval g hg.continuous x
    _ ≤ ∫ x : Plane, complexTraceEnergy g x ∂volume := le_rfl

theorem integrated_complexCoeffField_parseval (g : Plane → ℂ) (hg : ContDiff ℝ ∞ g)
    (hg2 : MemLp g 2 volume) :
    ∑' n : ℤ, ∫ x : Plane, ‖complexCoeffField g n x‖ ^ 2 ∂volume =
      ∫ x : Plane, ‖g x‖ ^ 2 ∂volume := by
  calc
    ∑' n : ℤ, ∫ x : Plane, ‖complexCoeffField g n x‖ ^ 2 ∂volume =
        ∫ x : Plane, complexTraceEnergy g x ∂volume := by
      have hcoeff : ∀ n : ℤ,
          Integrable (fun x : Plane => ‖complexCoeffField g n x‖ ^ 2) volume :=
        fun n => complexCoeffField_square_integrable g hg hg2 n
      have hsum := complexCoeffField_masses_summable g hg hg2
      have hsumNorm : Summable (fun n : ℤ =>
          ∫ x : Plane, ‖‖complexCoeffField g n x‖ ^ 2‖ ∂volume) := by
        apply hsum.congr
        intro n
        apply integral_congr_ae
        filter_upwards [] with x
        exact (Real.norm_of_nonneg (sq_nonneg _)).symm
      rw [integral_tsum_of_summable_integral_norm hcoeff hsumNorm]
      apply integral_congr_ae
      filter_upwards [] with x
      exact complexTrace_parseval g hg.continuous x
    _ = ∫ x : Plane, ‖g x‖ ^ 2 ∂volume := by
      have hf := complexTrace_square_joint_integrable g hg hg2
      have hswap :
          ∫ x : Plane, ∫ θ in Set.Ioc 0 period,
              ‖g (rotate θ x)‖ ^ 2 ∂volume ∂volume =
            ∫ θ in Set.Ioc 0 period, ∫ x : Plane,
              ‖g (rotate θ x)‖ ^ 2 ∂volume ∂volume := integral_integral_swap hf
      have hcomp (θ : ℝ) :
          ∫ x : Plane, ‖g (rotate θ x)‖ ^ 2 ∂volume =
            ∫ x : Plane, ‖g x‖ ^ 2 ∂volume := by
        exact (rotate_measurePreserving θ).integral_comp
          (rotate_measurableEmbedding θ) (fun x => ‖g x‖ ^ 2)
      calc
        ∫ x : Plane, complexTraceEnergy g x ∂volume =
            (period : ℝ)⁻¹ * ∫ x : Plane,
              ∫ θ in Set.Ioc 0 period, ‖g (rotate θ x)‖ ^ 2 ∂volume ∂volume := by
          simp_rw [complexTraceEnergy_eq_setIntegral]
          rw [integral_const_mul]
        _ = (period : ℝ)⁻¹ *
            ∫ θ in Set.Ioc 0 period, ∫ x : Plane,
              ‖g (rotate θ x)‖ ^ 2 ∂volume ∂volume := by rw [hswap]
        _ = (period : ℝ)⁻¹ *
            ∫ θ in Set.Ioc 0 period, ∫ x : Plane, ‖g x‖ ^ 2 ∂volume ∂volume := by
          congr 1
          apply integral_congr_ae
          filter_upwards [] with θ
          exact hcomp θ
        _ = ∫ x : Plane, ‖g x‖ ^ 2 ∂volume := by
          rw [← intervalIntegral.integral_of_le period_pos.le]
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          field_simp [ne_of_gt period_pos]

theorem coeffField_spin (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    coeffField (Velocity.rot 0 1 g) n x =
      Complex.I * (n : ℂ) * coeffField g n x := by
  change modeCoeff (spinTrace g x) n =
    Complex.I * (n : ℂ) * modeCoeff (trace g x) n
  exact trace_spinCoeff_all g hg x n

theorem coeffField_spin_mass (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) :
    ∫ x : Plane, ‖coeffField (Velocity.rot 0 1 g) n x‖ ^ 2 ∂volume =
      (n : ℝ) ^ 2 * ∫ x : Plane, ‖coeffField g n x‖ ^ 2 ∂volume := by
  have hpoint (x : Plane) :
      ‖coeffField (Velocity.rot 0 1 g) n x‖ ^ 2 =
        (n : ℝ) ^ 2 * ‖coeffField g n x‖ ^ 2 := by
    rw [coeffField_spin g hg n x]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    rw [mul_pow, sq_abs]
  calc
    ∫ x : Plane, ‖coeffField (Velocity.rot 0 1 g) n x‖ ^ 2 ∂volume =
        ∫ x : Plane, (n : ℝ) ^ 2 * ‖coeffField g n x‖ ^ 2 ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hpoint x
    _ = (n : ℝ) ^ 2 * ∫ x : Plane, ‖coeffField g n x‖ ^ 2 ∂volume := by
      rw [integral_const_mul]

theorem integrated_spinCoeff_parseval (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (_hg2 : MemLp g 2 volume)
    (hspin : MemLp (Velocity.rot 0 1 g) 2 volume) :
    ∑' n : ℤ, (n : ℝ) ^ 2 *
        (∫ x : Plane, ‖coeffField g n x‖ ^ 2 ∂volume) =
      ∫ x : Plane, (Velocity.rot 0 1 g x) ^ 2 ∂volume := by
  calc
    ∑' n : ℤ, (n : ℝ) ^ 2 *
        (∫ x : Plane, ‖coeffField g n x‖ ^ 2 ∂volume) =
      ∑' n : ℤ, ∫ x : Plane,
        ‖coeffField (Velocity.rot 0 1 g) n x‖ ^ 2 ∂volume := by
      apply tsum_congr
      intro n
      exact (coeffField_spin_mass g hg n).symm
    _ = ∫ x : Plane, (Velocity.rot 0 1 g x) ^ 2 ∂volume :=
      integrated_coeffField_parseval (Velocity.rot 0 1 g)
        (Velocity.smooth_rot 0 1 hg) hspin

def modeMass (g : Plane → ℝ) (n : ℤ) : ℝ :=
  ∫ x : Plane, ‖coeffField g n x‖ ^ 2 ∂volume

/-- The planar angular gap is exactly the sum of the fourth-minus-second angular moments.
This is an identity for the actual circle coefficients of the plane function. -/
theorem planeG_eq_mode_sum (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    Velocity.planeG 0 1 g = 4 * ∑' n : ℤ,
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * modeMass g n := by
  let F : Plane → ℝ := Velocity.rot 0 1 g
  let FF : Plane → ℝ := Velocity.rot 0 1 (Velocity.rot 0 1 g)
  have hF : ContDiff ℝ ∞ F := by exact Velocity.smooth_rot 0 1 h.smooth
  have hFF : ContDiff ℝ ∞ FF := by exact Velocity.smooth_rot 0 1 hF
  have hmassF (n : ℤ) : modeMass F n = (n : ℝ) ^ 2 * modeMass g n := by
    exact coeffField_spin_mass g h.smooth n
  have hparsevalF :
      ∑' n : ℤ, (n : ℝ) ^ 2 * modeMass F n = ∫ x : Plane, FF x ^ 2 ∂volume := by
    simpa [F, FF, modeMass] using
      integrated_spinCoeff_parseval F hF h.spin h.twice
  have hparsevalG :
      ∑' n : ℤ, (n : ℝ) ^ 2 * modeMass g n = ∫ x : Plane, F x ^ 2 ∂volume := by
    simpa [F, modeMass] using
      integrated_spinCoeff_parseval g h.smooth h.l2 h.spin
  have hparsevalFF :
      ∑' n : ℤ, (n : ℝ) ^ 4 * modeMass g n = ∫ x : Plane, FF x ^ 2 ∂volume := by
    calc
      ∑' n : ℤ, (n : ℝ) ^ 4 * modeMass g n =
          ∑' n : ℤ, (n : ℝ) ^ 2 * modeMass F n := by
        apply tsum_congr
        intro n
        rw [hmassF]
        ring
      _ = ∫ x : Plane, FF x ^ 2 ∂volume := hparsevalF
  have hmassFF (n : ℤ) : modeMass FF n = (n : ℝ) ^ 4 * modeMass g n := by
    calc
      modeMass FF n = (n : ℝ) ^ 2 * modeMass F n := by
        exact coeffField_spin_mass F hF n
      _ = (n : ℝ) ^ 4 * modeMass g n := by
        rw [hmassF]
        ring
  have hsum2 : Summable (fun n : ℤ => (n : ℝ) ^ 2 * modeMass g n) := by
    have hs := coeffField_masses_summable F hF h.spin
    convert hs using 1
    funext n
    exact (hmassF n).symm
  have hsum4 : Summable (fun n : ℤ => (n : ℝ) ^ 4 * modeMass g n) := by
    have hs := coeffField_masses_summable FF hFF h.twice
    convert hs using 1
    funext n
    exact (hmassFF n).symm
  unfold Velocity.planeG Velocity.normSq
  change 4 * ((∫ x : Plane, FF x ^ 2 ∂volume) -
      (∫ x : Plane, F x ^ 2 ∂volume)) = _
  rw [← hparsevalFF, ← hparsevalG]
  rw [← hsum4.tsum_sub hsum2]
  congr 1
  apply tsum_congr
  intro n
  ring

/-- Every integer angular mode has nonnegative fourth-minus-second weight, so the physical
angular gap is nonnegative. -/
theorem planeG_nonneg (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    0 ≤ Velocity.planeG 0 1 g := by
  rw [planeG_eq_mode_sum g h]
  apply mul_nonneg (by norm_num)
  apply tsum_nonneg
  intro n
  have hm : 0 ≤ modeMass g n := by
    apply integral_nonneg
    intro x
    exact sq_nonneg ‖coeffField g n x‖
  by_cases hzero : n = 0
  · simp [hzero]
  · have hweight : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
      by_cases hpos : 0 < n
      · have hc : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        exact mul_nonneg (sq_nonneg _) (by linarith)
      · have hc : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        exact mul_nonneg (sq_nonneg _) (by linarith)
    exact mul_nonneg hweight hm

def P (g : Plane → ℝ) (x : Plane) : ℂ :=
  Velocity.D 0 g x + Complex.I * Velocity.D 1 g x

def Q (g : Plane → ℝ) (x : Plane) : ℂ :=
  Velocity.D 0 g x - Complex.I * Velocity.D 1 g x

def P2 (g : Plane → ℝ) (x : Plane) : ℂ :=
  P (Velocity.D 0 g) x + Complex.I * P (Velocity.D 1 g) x

def orbitP (g : Plane → ℝ) (x : Plane) (θ : ℝ) : ℂ :=
  Velocity.D 0 (fun y => g (rotate θ y)) x +
    Complex.I * Velocity.D 1 (fun y => g (rotate θ y)) x

def orbitQ (g : Plane → ℝ) (x : Plane) (θ : ℝ) : ℂ :=
  Velocity.D 0 (fun y => g (rotate θ y)) x -
    Complex.I * Velocity.D 1 (fun y => g (rotate θ y)) x

theorem exp_angle_neg (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  have heq : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Real.cos_neg, Real.sin_neg]
  ring

theorem exp_angle_pos (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  have heq : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp
  ring

theorem orbitP_eq (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (x : Plane) (θ : ℝ) :
    orbitP g x θ = Complex.exp (-Complex.I * θ) * P g (rotate θ x) := by
  rw [orbitP, rotateComp_D_zero g hg θ x, rotateComp_D_one g hg θ x, P]
  rw [exp_angle_neg]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem orbitQ_eq (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (x : Plane) (θ : ℝ) :
    orbitQ g x θ = Complex.exp (Complex.I * θ) * Q g (rotate θ x) := by
  rw [orbitQ, rotateComp_D_zero g hg θ x, rotateComp_D_one g hg θ x, Q]
  rw [exp_angle_pos]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem orbitP_coeff_shift (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (x : Plane) (n : ℤ) :
    modeCoeff (orbitP g x) n = modeCoeff (fun θ => P g (rotate θ x)) (n + 1) := by
  rw [show orbitP g x = fun θ : ℝ =>
      Complex.exp (-Complex.I * (θ : ℂ)) * P g (rotate θ x) by
    funext θ
    exact orbitP_eq g hg x θ]
  exact modeCoeff_mul_exp_neg _ n

theorem orbitQ_coeff_shift (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (x : Plane) (n : ℤ) :
    modeCoeff (orbitQ g x) n = modeCoeff (fun θ => Q g (rotate θ x)) (n - 1) := by
  rw [show orbitQ g x = fun θ : ℝ =>
      Complex.exp (Complex.I * (θ : ℂ)) * Q g (rotate θ x) by
    funext θ
    exact orbitQ_eq g hg x θ]
  exact modeCoeff_mul_exp_pos _ n

theorem rotate_D_zero_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (x : Plane) :
    Continuous (fun θ : ℝ => (Velocity.D 0 (fun y => g (rotate θ y)) x : ℂ)) := by
  have hrDiff : ContDiff ℝ ∞ (fun θ : ℝ => rotate θ x) := by
    apply contDiff_pi'
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun θ : ℝ => rotate θ x 0)
      rw [show (fun θ : ℝ => rotate θ x 0) =
          fun θ => Real.cos θ * x 0 - Real.sin θ * x 1 by
          funext θ
          exact (rotate_coordinates θ x).1]
      fun_prop
    · change ContDiff ℝ ∞ (fun θ : ℝ => rotate θ x 1)
      rw [show (fun θ : ℝ => rotate θ x 1) =
          fun θ => Real.sin θ * x 0 + Real.cos θ * x 1 by
          funext θ
          exact (rotate_coordinates θ x).2]
      fun_prop
  have hr : Continuous (fun θ : ℝ => rotate θ x) :=
    hrDiff.continuous
  have hd0 : Continuous (fun θ : ℝ => Velocity.D 0 g (rotate θ x)) :=
    (Velocity.smooth_D (i := 0) hg).continuous.comp hr
  have hd1 : Continuous (fun θ : ℝ => Velocity.D 1 g (rotate θ x)) :=
    (Velocity.smooth_D (i := 1) hg).continuous.comp hr
  have heq : (fun θ : ℝ => (Velocity.D 0 (fun y => g (rotate θ y)) x : ℂ)) =
      fun θ => ((Real.cos θ * Velocity.D 0 g (rotate θ x) +
        Real.sin θ * Velocity.D 1 g (rotate θ x) : ℝ) : ℂ) := by
    funext θ
    exact congrArg Complex.ofReal (rotateComp_D_zero g hg θ x)
  rw [heq]
  exact Complex.ofRealCLM.continuous.comp
    ((Real.continuous_cos.mul hd0).add (Real.continuous_sin.mul hd1))

theorem rotate_D_one_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (x : Plane) :
    Continuous (fun θ : ℝ => (Velocity.D 1 (fun y => g (rotate θ y)) x : ℂ)) := by
  have hrDiff : ContDiff ℝ ∞ (fun θ : ℝ => rotate θ x) := by
    apply contDiff_pi'
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun θ : ℝ => rotate θ x 0)
      rw [show (fun θ : ℝ => rotate θ x 0) =
          fun θ => Real.cos θ * x 0 - Real.sin θ * x 1 by
          funext θ
          exact (rotate_coordinates θ x).1]
      fun_prop
    · change ContDiff ℝ ∞ (fun θ : ℝ => rotate θ x 1)
      rw [show (fun θ : ℝ => rotate θ x 1) =
          fun θ => Real.sin θ * x 0 + Real.cos θ * x 1 by
          funext θ
          exact (rotate_coordinates θ x).2]
      fun_prop
  have hr : Continuous (fun θ : ℝ => rotate θ x) :=
    hrDiff.continuous
  have hd0 : Continuous (fun θ : ℝ => Velocity.D 0 g (rotate θ x)) :=
    (Velocity.smooth_D (i := 0) hg).continuous.comp hr
  have hd1 : Continuous (fun θ : ℝ => Velocity.D 1 g (rotate θ x)) :=
    (Velocity.smooth_D (i := 1) hg).continuous.comp hr
  have heq : (fun θ : ℝ => (Velocity.D 1 (fun y => g (rotate θ y)) x : ℂ)) =
      fun θ => ((-Real.sin θ * Velocity.D 0 g (rotate θ x) +
        Real.cos θ * Velocity.D 1 g (rotate θ x) : ℝ) : ℂ) := by
    funext θ
    exact congrArg Complex.ofReal (rotateComp_D_one g hg θ x)
  rw [heq]
  exact Complex.ofRealCLM.continuous.comp
    ((Real.continuous_sin.neg.mul hd0).add (Real.continuous_cos.mul hd1))

theorem coeffField_P_coeff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    fderiv ℝ (coeffField g n) x (Velocity.e 0) +
        Complex.I * fderiv ℝ (coeffField g n) x (Velocity.e 1) =
      modeCoeff (orbitP g x) n := by
  have hD0 := rotate_D_zero_continuous g hg x
  have hD1 := rotate_D_one_continuous g hg x
  calc
    fderiv ℝ (coeffField g n) x (Velocity.e 0) +
        Complex.I * fderiv ℝ (coeffField g n) x (Velocity.e 1) =
      modeCoeff (fun θ => (Velocity.D 0 (fun y => g (rotate θ y)) x : ℂ)) n +
        Complex.I * modeCoeff (fun θ =>
          (Velocity.D 1 (fun y => g (rotate θ y)) x : ℂ)) n := by
      rw [coeffField_D_coeff g hg n x 0, coeffField_D_coeff g hg n x 1]
    _ = modeCoeff (orbitP g x) n := by
      rw [show orbitP g x = fun θ =>
        (Velocity.D 0 (fun y => g (rotate θ y)) x : ℂ) +
          Complex.I * (Velocity.D 1 (fun y => g (rotate θ y)) x : ℂ) by rfl]
      exact (modeCoeff_add_const_mul hD0 hD1 Complex.I n).symm

theorem coeffField_Q_coeff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    fderiv ℝ (coeffField g n) x (Velocity.e 0) -
        Complex.I * fderiv ℝ (coeffField g n) x (Velocity.e 1) =
      modeCoeff (orbitQ g x) n := by
  have hD0 := rotate_D_zero_continuous g hg x
  have hD1 := rotate_D_one_continuous g hg x
  calc
    fderiv ℝ (coeffField g n) x (Velocity.e 0) -
        Complex.I * fderiv ℝ (coeffField g n) x (Velocity.e 1) =
      modeCoeff (fun θ => (Velocity.D 0 (fun y => g (rotate θ y)) x : ℂ)) n -
        Complex.I * modeCoeff (fun θ =>
          (Velocity.D 1 (fun y => g (rotate θ y)) x : ℂ)) n := by
      rw [coeffField_D_coeff g hg n x 0, coeffField_D_coeff g hg n x 1]
    _ = modeCoeff (orbitQ g x) n := by
      rw [show orbitQ g x = fun θ =>
          (Velocity.D 0 (fun y => g (rotate θ y)) x : ℂ) +
            (-Complex.I) * (Velocity.D 1 (fun y => g (rotate θ y)) x : ℂ) by
          funext θ
          simp [orbitQ, sub_eq_add_neg]]
      simpa [sub_eq_add_neg] using
        (modeCoeff_add_const_mul hD0 hD1 (-Complex.I) n).symm

theorem coeffField_P_shift (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    fderiv ℝ (coeffField g n) x (Velocity.e 0) +
        Complex.I * fderiv ℝ (coeffField g n) x (Velocity.e 1) =
      modeCoeff (fun θ => P g (rotate θ x)) (n + 1) := by
  calc
    _ = modeCoeff (orbitP g x) n := coeffField_P_coeff g hg n x
    _ = _ := orbitP_coeff_shift g hg x n

theorem coeffField_Q_shift (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    fderiv ℝ (coeffField g n) x (Velocity.e 0) -
        Complex.I * fderiv ℝ (coeffField g n) x (Velocity.e 1) =
      modeCoeff (fun θ => Q g (rotate θ x)) (n - 1) := by
  calc
    _ = modeCoeff (orbitQ g x) n := coeffField_Q_coeff g hg n x
    _ = _ := orbitQ_coeff_shift g hg x n

def Pmode (g : Plane → ℝ) (n : ℤ) (x : Plane) : ℂ :=
  fderiv ℝ (coeffField g n) x (Velocity.e 0) +
    Complex.I * fderiv ℝ (coeffField g n) x (Velocity.e 1)

def Qmode (g : Plane → ℝ) (n : ℤ) (x : Plane) : ℂ :=
  fderiv ℝ (coeffField g n) x (Velocity.e 0) -
    Complex.I * fderiv ℝ (coeffField g n) x (Velocity.e 1)

def P2mode (g : Plane → ℝ) (n : ℤ) (x : Plane) : ℂ :=
  fderiv ℝ (fun y => Pmode g n y) x (Velocity.e 0) +
    Complex.I * fderiv ℝ (fun y => Pmode g n y) x (Velocity.e 1)

def deltaPairMode (g : Plane → ℝ) (n : ℤ) (x : Plane) : ℝ :=
  (Pmode g (n - 1) x * star (Qmode g (n + 1) x)).re

/-- Complex Parseval after the first Wirtinger derivative, with the exact angular shift. -/
theorem complexCoeffField_P_shift (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (m : ℤ) (x : Plane) :
    complexCoeffField (P g) m x = Pmode g (m - 1) x := by
  change modeCoeff (fun θ => P g (rotate θ x)) m = _
  have h := coeffField_P_shift g hg (m - 1) x
  have hm : (m - 1) + 1 = m := by omega
  rw [hm] at h
  exact h.symm

theorem complexCoeffField_Q_shift (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (m : ℤ) (x : Plane) :
    complexCoeffField (Q g) m x = Qmode g (m + 1) x := by
  change modeCoeff (fun θ => Q g (rotate θ x)) m = _
  have h := coeffField_Q_shift g hg (m + 1) x
  have hm : (m + 1) - 1 = m := by omega
  rw [hm] at h
  exact h.symm

theorem coeffField_P_linear (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    complexCoeffField (P g) n x = coeffField (Velocity.D 0 g) n x +
      Complex.I * coeffField (Velocity.D 1 g) n x := by
  change modeCoeff (complexTrace (P g) x) n = _
  have htrace : complexTrace (P g) x = fun θ =>
      trace (Velocity.D 0 g) x θ + Complex.I * trace (Velocity.D 1 g) x θ := by
    funext θ
    simp [complexTrace, trace, P]
  rw [htrace]
  exact modeCoeff_add_const_mul
    (trace_continuous (Velocity.D 0 g) (Velocity.smooth_D 0 hg).continuous x)
    (trace_continuous (Velocity.D 1 g) (Velocity.smooth_D 1 hg).continuous x)
    Complex.I n

theorem coeffField_Q_linear (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    complexCoeffField (Q g) n x = coeffField (Velocity.D 0 g) n x -
      Complex.I * coeffField (Velocity.D 1 g) n x := by
  change modeCoeff (complexTrace (Q g) x) n = _
  have htrace : complexTrace (Q g) x = fun θ =>
      trace (Velocity.D 0 g) x θ - Complex.I * trace (Velocity.D 1 g) x θ := by
    funext θ
    simp [complexTrace, trace, Q, sub_eq_add_neg]
  rw [htrace]
  calc
    modeCoeff (fun θ => trace (Velocity.D 0 g) x θ -
        Complex.I * trace (Velocity.D 1 g) x θ) n =
      modeCoeff (fun θ => trace (Velocity.D 0 g) x θ +
        (-Complex.I) * trace (Velocity.D 1 g) x θ) n := by
          congr 1
          funext θ
          ring
    _ = coeffField (Velocity.D 0 g) n x -
        Complex.I * coeffField (Velocity.D 1 g) n x := by
      simpa [coeffField, sub_eq_add_neg, neg_mul] using
        (modeCoeff_add_const_mul
          (trace_continuous (Velocity.D 0 g) (Velocity.smooth_D 0 hg).continuous x)
          (trace_continuous (Velocity.D 1 g) (Velocity.smooth_D 1 hg).continuous x)
          (-Complex.I) n)

theorem orbitP_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    Continuous (orbitP g x) := by
  have h0 := rotate_D_zero_continuous g hg x
  have h1 := rotate_D_one_continuous g hg x
  change Continuous (fun θ =>
    (Velocity.D 0 (fun y => g (rotate θ y)) x : ℂ) +
      Complex.I * (Velocity.D 1 (fun y => g (rotate θ y)) x : ℂ))
  exact h0.add (continuous_const.mul h1)

theorem orbitQ_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    Continuous (orbitQ g x) := by
  have h0 := rotate_D_zero_continuous g hg x
  have h1 := rotate_D_one_continuous g hg x
  change Continuous (fun θ =>
    (Velocity.D 0 (fun y => g (rotate θ y)) x : ℂ) -
      Complex.I * (Velocity.D 1 (fun y => g (rotate θ y)) x : ℂ))
  exact h0.sub (continuous_const.mul h1)

theorem coeffField_D0_formula (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    fderiv ℝ (coeffField g n) x (Velocity.e 0) =
      (1 / 2 : ℂ) *
        (coeffField (Velocity.D 0 g) (n + 1) x +
          Complex.I * coeffField (Velocity.D 1 g) (n + 1) x +
          coeffField (Velocity.D 0 g) (n - 1) x -
          Complex.I * coeffField (Velocity.D 1 g) (n - 1) x) := by
  have hsplit : (fun θ : ℝ =>
      (Velocity.D 0 (fun y => g (rotate θ y)) x : ℂ)) =
      fun θ => (1 / 2 : ℂ) * (orbitP g x θ + orbitQ g x θ) := by
    funext θ
    dsimp [orbitP, orbitQ]
    ring
  calc
    fderiv ℝ (coeffField g n) x (Velocity.e 0) =
        modeCoeff (fun θ =>
          (Velocity.D 0 (fun y => g (rotate θ y)) x : ℂ)) n :=
      coeffField_D_coeff g hg n x 0
    _ = (1 / 2 : ℂ) *
          (modeCoeff (orbitP g x) n + modeCoeff (orbitQ g x) n) := by
      rw [hsplit, modeCoeff_const_mul, modeCoeff_add
        (orbitP_continuous g hg x) (orbitQ_continuous g hg x)]
    _ = (1 / 2 : ℂ) *
          (coeffField (Velocity.D 0 g) (n + 1) x +
            Complex.I * coeffField (Velocity.D 1 g) (n + 1) x +
            coeffField (Velocity.D 0 g) (n - 1) x -
            Complex.I * coeffField (Velocity.D 1 g) (n - 1) x) := by
      rw [orbitP_coeff_shift g hg x n, orbitQ_coeff_shift g hg x n]
      change (1 / 2 : ℂ) *
        (complexCoeffField (P g) (n + 1) x + complexCoeffField (Q g) (n - 1) x) = _
      rw [coeffField_P_linear g hg (n + 1) x, coeffField_Q_linear g hg (n - 1) x]
      ring

theorem coeffField_D1_formula (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    fderiv ℝ (coeffField g n) x (Velocity.e 1) =
      (-Complex.I / 2) *
        (coeffField (Velocity.D 0 g) (n + 1) x +
          Complex.I * coeffField (Velocity.D 1 g) (n + 1) x -
          coeffField (Velocity.D 0 g) (n - 1) x +
          Complex.I * coeffField (Velocity.D 1 g) (n - 1) x) := by
  have hsplit : (fun θ : ℝ =>
      (Velocity.D 1 (fun y => g (rotate θ y)) x : ℂ)) =
      fun θ => (-Complex.I / 2) * (orbitP g x θ - orbitQ g x θ) := by
    funext θ
    dsimp [orbitP, orbitQ]
    ring_nf
    rw [Complex.I_sq]
    ring
  calc
    fderiv ℝ (coeffField g n) x (Velocity.e 1) =
        modeCoeff (fun θ =>
          (Velocity.D 1 (fun y => g (rotate θ y)) x : ℂ)) n :=
      coeffField_D_coeff g hg n x 1
    _ = (-Complex.I / 2) *
          (modeCoeff (orbitP g x) n - modeCoeff (orbitQ g x) n) := by
      rw [hsplit]
      rw [modeCoeff_const_mul]
      congr 1
      rw [show modeCoeff (fun θ => orbitP g x θ - orbitQ g x θ) n =
          modeCoeff (fun θ => orbitP g x θ + (-1 : ℂ) * orbitQ g x θ) n by
            congr 1
            funext θ
            ring]
      rw [modeCoeff_add_const_mul (orbitP_continuous g hg x)
        (orbitQ_continuous g hg x) (-1) n]
      simp [sub_eq_add_neg]
    _ = (-Complex.I / 2) *
          (coeffField (Velocity.D 0 g) (n + 1) x +
            Complex.I * coeffField (Velocity.D 1 g) (n + 1) x -
            coeffField (Velocity.D 0 g) (n - 1) x +
            Complex.I * coeffField (Velocity.D 1 g) (n - 1) x) := by
      rw [orbitP_coeff_shift g hg x n, orbitQ_coeff_shift g hg x n]
      change (-Complex.I / 2 : ℂ) *
        (complexCoeffField (P g) (n + 1) x - complexCoeffField (Q g) (n - 1) x) = _
      rw [coeffField_P_linear g hg (n + 1) x, coeffField_Q_linear g hg (n - 1) x]
      ring

theorem coeffField_coordDeriv_continuous (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (i : Fin 2) :
    Continuous (fun x => fderiv ℝ (coeffField g n) x (Velocity.e i)) := by
  have hc0p : Continuous (coeffField (Velocity.D 0 g) (n + 1)) :=
    coeffField_continuous _ (Velocity.smooth_D 0 hg) (n + 1)
  have hc1p : Continuous (coeffField (Velocity.D 1 g) (n + 1)) :=
    coeffField_continuous _ (Velocity.smooth_D 1 hg) (n + 1)
  have hc0m : Continuous (coeffField (Velocity.D 0 g) (n - 1)) :=
    coeffField_continuous _ (Velocity.smooth_D 0 hg) (n - 1)
  have hc1m : Continuous (coeffField (Velocity.D 1 g) (n - 1)) :=
    coeffField_continuous _ (Velocity.smooth_D 1 hg) (n - 1)
  fin_cases i
  · change Continuous (fun x => fderiv ℝ (coeffField g n) x (Velocity.e 0))
    rw [show (fun x => fderiv ℝ (coeffField g n) x (Velocity.e 0)) =
        fun x => (1 / 2 : ℂ) *
          (coeffField (Velocity.D 0 g) (n + 1) x +
            Complex.I * coeffField (Velocity.D 1 g) (n + 1) x +
            coeffField (Velocity.D 0 g) (n - 1) x -
            Complex.I * coeffField (Velocity.D 1 g) (n - 1) x) by
      funext x
      exact coeffField_D0_formula g hg n x]
    fun_prop
  · change Continuous (fun x => fderiv ℝ (coeffField g n) x (Velocity.e 1))
    rw [show (fun x => fderiv ℝ (coeffField g n) x (Velocity.e 1)) =
        fun x => (-Complex.I / 2) *
          (coeffField (Velocity.D 0 g) (n + 1) x +
            Complex.I * coeffField (Velocity.D 1 g) (n + 1) x -
            coeffField (Velocity.D 0 g) (n - 1) x +
            Complex.I * coeffField (Velocity.D 1 g) (n - 1) x) by
      funext x
      exact coeffField_D1_formula g hg n x]
    fun_prop

theorem deltaPairMode_eq_derivative_modes (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    deltaPairMode g n x =
      ‖coeffField (Velocity.D 0 g) n x‖ ^ 2 -
        ‖coeffField (Velocity.D 1 g) n x‖ ^ 2 := by
  have hp : Pmode g (n - 1) x = coeffField (Velocity.D 0 g) n x +
      Complex.I * coeffField (Velocity.D 1 g) n x := by
    calc
      Pmode g (n - 1) x = complexCoeffField (P g) n x :=
        (complexCoeffField_P_shift g hg n x).symm
      _ = _ := coeffField_P_linear g hg n x
  have hq : Qmode g (n + 1) x = coeffField (Velocity.D 0 g) n x -
      Complex.I * coeffField (Velocity.D 1 g) n x := by
    calc
      Qmode g (n + 1) x = complexCoeffField (Q g) n x :=
        (complexCoeffField_Q_shift g hg n x).symm
      _ = _ := coeffField_Q_linear g hg n x
  dsimp [deltaPairMode]
  rw [hp, hq]
  simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm]
  rw [Complex.normSq_apply, Complex.normSq_apply]
  ring

/-- The anisotropy is a true sum of the shifted Wirtinger pairings of neighboring angular modes. -/
theorem planeDelta_eq_pair_sum (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    Velocity.planeDelta 0 1 g / 4 =
      ∑' n : ℤ, ∫ x : Plane, deltaPairMode g n x ∂volume := by
  let g0 : Plane → ℝ := Velocity.D 0 g
  let g1 : Plane → ℝ := Velocity.D 1 g
  have hg0 : ContDiff ℝ ∞ g0 := Velocity.smooth_D 0 h.smooth
  have hg1 : ContDiff ℝ ∞ g1 := Velocity.smooth_D 1 h.smooth
  have hmass0 : Summable (fun n : ℤ =>
      ∫ x : Plane, ‖coeffField g0 n x‖ ^ 2 ∂volume) :=
    coeffField_masses_summable g0 hg0 (h.grad 0)
  have hmass1 : Summable (fun n : ℤ =>
      ∫ x : Plane, ‖coeffField g1 n x‖ ^ 2 ∂volume) :=
    coeffField_masses_summable g1 hg1 (h.grad 1)
  have hpairInt (n : ℤ) : Integrable (fun x : Plane => deltaPairMode g n x) volume := by
    have hi0 := coeffField_square_integrable g0 hg0 (h.grad 0) n
    have hi1 := coeffField_square_integrable g1 hg1 (h.grad 1) n
    rw [show (fun x : Plane => deltaPairMode g n x) = fun x =>
        ‖coeffField g0 n x‖ ^ 2 - ‖coeffField g1 n x‖ ^ 2 by
      funext x
      exact deltaPairMode_eq_derivative_modes g h.smooth n x]
    exact hi0.sub hi1
  have hpairIntegral (n : ℤ) :
      ∫ x : Plane, deltaPairMode g n x ∂volume =
        (∫ x : Plane, ‖coeffField g0 n x‖ ^ 2 ∂volume) -
          ∫ x : Plane, ‖coeffField g1 n x‖ ^ 2 ∂volume := by
    calc
      ∫ x : Plane, deltaPairMode g n x ∂volume =
          ∫ x : Plane, ‖coeffField g0 n x‖ ^ 2 -
            ‖coeffField g1 n x‖ ^ 2 ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact deltaPairMode_eq_derivative_modes g h.smooth n x
      _ = _ := integral_sub
        (coeffField_square_integrable g0 hg0 (h.grad 0) n)
        (coeffField_square_integrable g1 hg1 (h.grad 1) n)
  have hsumPair : Summable (fun n : ℤ =>
      ∫ x : Plane, deltaPairMode g n x ∂volume) := by
    apply (hmass0.sub hmass1).congr
    intro n
    exact (hpairIntegral n).symm
  have hParseval0 := integrated_coeffField_parseval g0 hg0 (h.grad 0)
  have hParseval1 := integrated_coeffField_parseval g1 hg1 (h.grad 1)
  unfold Velocity.planeDelta Velocity.normSq
  calc
    (4 * ∫ x : Plane, (Velocity.D 0 g x) ^ 2 ∂volume -
      4 * ∫ x : Plane, (Velocity.D 1 g x) ^ 2 ∂volume) / 4 =
        (∫ x : Plane, (Velocity.D 0 g x) ^ 2 ∂volume -
          ∫ x : Plane, (Velocity.D 1 g x) ^ 2 ∂volume) := by ring
    _ = (∑' n : ℤ, ∫ x : Plane, ‖coeffField g0 n x‖ ^ 2 ∂volume) -
        (∑' n : ℤ, ∫ x : Plane, ‖coeffField g1 n x‖ ^ 2 ∂volume) := by
      rw [← hParseval0, ← hParseval1]
    _ = ∑' n : ℤ, ∫ x : Plane, deltaPairMode g n x ∂volume := by
      rw [← hmass0.tsum_sub hmass1]
      apply tsum_congr
      intro n
      exact (hpairIntegral n).symm

theorem P2mode_eq_shifted_coeff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (n : ℤ) (x : Plane) :
    P2mode g n x = Pmode (Velocity.D 0 g) (n + 1) x +
      Complex.I * Pmode (Velocity.D 1 g) (n + 1) x := by
  have hfun : Pmode g n = fun y =>
      coeffField (Velocity.D 0 g) (n + 1) y +
        Complex.I * coeffField (Velocity.D 1 g) (n + 1) y := by
    funext y
    calc
      Pmode g n y = modeCoeff (fun θ => P g (rotate θ y)) (n + 1) :=
        coeffField_P_shift g hg n y
      _ = complexCoeffField (P g) (n + 1) y := rfl
      _ = _ := coeffField_P_linear g hg (n + 1) y
  have hdf0 := coeffField_hasFDerivAt (Velocity.D 0 g)
    (Velocity.smooth_D 0 hg) (n + 1) x
  have hdf1 := coeffField_hasFDerivAt (Velocity.D 1 g)
    (Velocity.smooth_D 1 hg) (n + 1) x
  let L0 : Plane →L[ℝ] ℂ := (period : ℝ)⁻¹ • ∫ θ in Set.Ioc 0 period,
    fderiv ℝ (fun y => modeIntegrand (Velocity.D 0 g) (n + 1) y θ) x ∂volume
  let L1 : Plane →L[ℝ] ℂ := (period : ℝ)⁻¹ • ∫ θ in Set.Ioc 0 period,
    fderiv ℝ (fun y => modeIntegrand (Velocity.D 1 g) (n + 1) y θ) x ∂volume
  have hdf0' : HasFDerivAt (coeffField (Velocity.D 0 g) (n + 1)) L0 x := by
    simpa [L0] using hdf0
  have hdf1' : HasFDerivAt (coeffField (Velocity.D 1 g) (n + 1)) L1 x := by
    simpa [L1] using hdf1
  have hsum := hdf0'.add (hdf1'.const_mul Complex.I)
  have hsum' : HasFDerivAt (fun y =>
      coeffField (Velocity.D 0 g) (n + 1) y +
        Complex.I * coeffField (Velocity.D 1 g) (n + 1) y)
      (L0 + Complex.I • L1) x := by
    convert hsum using 1
  have hdp : HasFDerivAt (fun y => Pmode g n y)
      (L0 + Complex.I • L1) x := by
    simpa only [← hfun] using hsum'
  change fderiv ℝ (fun y => Pmode g n y) x (Velocity.e 0) +
      Complex.I * fderiv ℝ (fun y => Pmode g n y) x (Velocity.e 1) = _
  rw [hdp.fderiv]
  dsimp [Pmode]
  rw [hdf0'.fderiv, hdf1'.fderiv]
  simp [smul_eq_mul]
  ring

/-- The second Wirtinger derivative is square summable over the actual integer-indexed plane
coefficients, and its Parseval sum is the physical Hessian combination. -/
theorem planeP2mode_parseval (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    ∑' n : ℤ, ∫ x : Plane, ‖P2mode g n x‖ ^ 2 ∂volume =
      ∫ x : Plane, ‖P2 g x‖ ^ 2 ∂volume := by
  let g0 : Plane → ℝ := Velocity.D 0 g
  let g1 : Plane → ℝ := Velocity.D 1 g
  have hg0 : ContDiff ℝ ∞ g0 := Velocity.smooth_D 0 h.smooth
  have hg1 : ContDiff ℝ ∞ g1 := Velocity.smooth_D 1 h.smooth
  have hP2eq : P2 g = fun x => P g0 x + Complex.I * P g1 x := by
    funext x
    rfl
  have hP0smooth : ContDiff ℝ ∞ (P g0) := by
    unfold P
    exact (Complex.ofRealCLM.contDiff.comp (Velocity.smooth_D 0 hg0)).add
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Velocity.smooth_D 1 hg0))))
  have hP1smooth : ContDiff ℝ ∞ (P g1) := by
    unfold P
    exact (Complex.ofRealCLM.contDiff.comp (Velocity.smooth_D 0 hg1)).add
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Velocity.smooth_D 1 hg1))))
  have hP2smooth : ContDiff ℝ ∞ (P2 g) := by
    rw [hP2eq]
    exact hP0smooth.add (contDiff_const.mul hP1smooth)
  have hD00 : MemLp (fun x : Plane => (Velocity.D 0 (Velocity.D 0 g) x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.hess 0 0)
  have hD10 : MemLp (fun x : Plane => (Velocity.D 1 (Velocity.D 0 g) x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.hess 1 0)
  have hD01 : MemLp (fun x : Plane => (Velocity.D 0 (Velocity.D 1 g) x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.hess 0 1)
  have hD11 : MemLp (fun x : Plane => (Velocity.D 1 (Velocity.D 1 g) x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.hess 1 1)
  have hP0L2 : MemLp (P g0) 2 volume := by
    change MemLp (fun x => (Velocity.D 0 (Velocity.D 0 g) x : ℂ) +
      Complex.I * (Velocity.D 1 (Velocity.D 0 g) x : ℂ)) 2 volume
    exact hD00.add (hD10.const_mul Complex.I)
  have hP1L2 : MemLp (P g1) 2 volume := by
    change MemLp (fun x => (Velocity.D 0 (Velocity.D 1 g) x : ℂ) +
      Complex.I * (Velocity.D 1 (Velocity.D 1 g) x : ℂ)) 2 volume
    exact hD01.add (hD11.const_mul Complex.I)
  have hP2L2 : MemLp (P2 g) 2 volume := by
    rw [hP2eq]
    exact hP0L2.add (hP1L2.const_mul Complex.I)
  have hparseval := integrated_complexCoeffField_parseval (P2 g) hP2smooth hP2L2
  have hcoeff (n : ℤ) (x : Plane) :
      complexCoeffField (P2 g) (n + 2) x = P2mode g n x := by
    calc
      complexCoeffField (P2 g) (n + 2) x =
          complexCoeffField (P g0) (n + 2) x +
            Complex.I * complexCoeffField (P g1) (n + 2) x := by
        change modeCoeff (complexTrace (P2 g) x) (n + 2) = _
        have htrace : complexTrace (P2 g) x = fun θ =>
            complexTrace (P g0) x θ + Complex.I * complexTrace (P g1) x θ := by
          funext θ
          rw [hP2eq]
          rfl
        rw [htrace]
        exact modeCoeff_add_const_mul
          (complexTrace_continuous (P g0) hP0smooth.continuous x)
          (complexTrace_continuous (P g1) hP1smooth.continuous x) Complex.I (n + 2)
      _ = Pmode g0 (n + 1) x + Complex.I * Pmode g1 (n + 1) x := by
        rw [complexCoeffField_P_shift g0 hg0 (n + 2) x,
          complexCoeffField_P_shift g1 hg1 (n + 2) x]
        have hn : (n + 2) - 1 = n + 1 := by omega
        rw [hn]
      _ = P2mode g n x := (P2mode_eq_shifted_coeff g h.smooth n x).symm
  have hpoint (n : ℤ) :
      ∫ x : Plane, ‖complexCoeffField (P2 g) (n + 2) x‖ ^ 2 ∂volume =
        ∫ x : Plane, ‖P2mode g n x‖ ^ 2 ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hcoeff]
  have hreindex :
      (∑' n : ℤ, ∫ x : Plane, ‖complexCoeffField (P2 g) (n + 2) x‖ ^ 2 ∂volume) =
        ∑' m : ℤ, ∫ x : Plane, ‖complexCoeffField (P2 g) m x‖ ^ 2 ∂volume := by
    simpa only [Equiv.coe_addRight] using
      (Equiv.addRight (2 : ℤ)).tsum_eq
        (fun m : ℤ => ∫ x : Plane, ‖complexCoeffField (P2 g) m x‖ ^ 2 ∂volume)
  calc
    ∑' n : ℤ, ∫ x : Plane, ‖P2mode g n x‖ ^ 2 ∂volume =
        ∑' n : ℤ, ∫ x : Plane,
          ‖complexCoeffField (P2 g) (n + 2) x‖ ^ 2 ∂volume := by
      apply tsum_congr
      intro n
      exact (hpoint n).symm
    _ = ∑' m : ℤ, ∫ x : Plane, ‖complexCoeffField (P2 g) m x‖ ^ 2 ∂volume := hreindex
    _ = ∫ x : Plane, ‖P2 g x‖ ^ 2 ∂volume := hparseval

/-- The physical Laplacian energy is the countable sum of the actual second Wirtinger mode
energies. The determinant cancellation is supplied by `FourierDomain.laplace_energy`. -/
theorem planeM_eq_P2mode_sum (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    Velocity.planeM 0 1 g / 4 =
      ∑' n : ℤ, ∫ x : Plane, ‖P2mode g n x‖ ^ 2 ∂volume := by
  have hform (x : Plane) : P2 g x =
      (Velocity.D 0 (Velocity.D 0 g) x - Velocity.D 1 (Velocity.D 1 g) x : ℂ) +
        Complex.I * (2 * Velocity.D 0 (Velocity.D 1 g) x : ℂ) := by
    dsimp [P2, P]
    rw [Velocity.D_comm 1 0 x h.smooth]
    rw [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    ring
  have hnorm (x : Plane) : ‖P2 g x‖ ^ 2 =
      (Velocity.D 0 (Velocity.D 0 g) x - Velocity.D 1 (Velocity.D 1 g) x) ^ 2 +
        (2 * Velocity.D 0 (Velocity.D 1 g) x) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hform]
    simp [Complex.normSq]
    ring_nf
  have hint : ∫ x : Plane, ‖P2 g x‖ ^ 2 ∂volume =
      ∫ x : Plane, ((Velocity.D 0 (Velocity.D 0 g) x -
          Velocity.D 1 (Velocity.D 1 g) x) ^ 2 +
        (2 * Velocity.D 0 (Velocity.D 1 g) x) ^ 2) ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact hnorm x
  calc
    Velocity.planeM 0 1 g / 4 = ∫ x : Plane, ‖P2 g x‖ ^ 2 ∂volume := by
      rw [h.laplace_energy, ← hint]
      ring
    _ = ∑' n : ℤ, ∫ x : Plane, ‖P2mode g n x‖ ^ 2 ∂volume :=
      (planeP2mode_parseval g h).symm

/-- The angularly weighted first-derivative energy is the plane B quantity. The coefficients and
their derivatives here are the actual spatial profiles obtained from the rotation integrals. -/
theorem planeB_hasSum (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    HasSum (fun n : ℤ => (n : ℝ) ^ 2 * ∫ x : Plane, ‖Pmode g n x‖ ^ 2 ∂volume)
      (Velocity.planeB 0 1 g / 4) := by
  let F : Plane → ℝ := Velocity.rot 0 1 g
  have hF : ContDiff ℝ ∞ F := Velocity.smooth_rot 0 1 h.smooth
  have hPF : ContDiff ℝ ∞ (P F) := by
    unfold P
    exact (Complex.ofRealCLM.contDiff.comp (Velocity.smooth_D 0 hF)).add
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Velocity.smooth_D 1 hF))))
  have hP0 : MemLp (fun x : Plane => (Velocity.D 0 F x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (h.mixed 0)
  have hP1 : MemLp (fun x : Plane => Complex.I * (Velocity.D 1 F x : ℂ)) 2 volume :=
    (Complex.ofRealCLM.comp_memLp' (h.mixed 1)).const_mul Complex.I
  have hPL2 : MemLp (P F) 2 volume := by
    change MemLp (fun x => (Velocity.D 0 F x : ℂ) +
      Complex.I * (Velocity.D 1 F x : ℂ)) 2 volume
    exact hP0.add hP1
  have hparseval := integrated_complexCoeffField_parseval (P F) hPF hPL2
  have hfun (n : ℤ) : coeffField F n =
      fun x => Complex.I * (n : ℂ) * coeffField g n x := by
    funext x
    exact coeffField_spin g h.smooth n x
  have hderiv (n : ℤ) (x : Plane) (i : Fin 2) :
      fderiv ℝ (coeffField F n) x (Velocity.e i) =
        Complex.I * (n : ℂ) * fderiv ℝ (coeffField g n) x (Velocity.e i) := by
    rw [hfun n, fderiv_const_mul
      ((coeffField_hasFDerivAt g h.smooth n x).differentiableAt) (Complex.I * (n : ℂ))]
    simp [smul_eq_mul]
  have hpoint (n : ℤ) :
      ∫ x : Plane, ‖complexCoeffField (P F) (n + 1) x‖ ^ 2 ∂volume =
        (n : ℝ) ^ 2 * ∫ x : Plane, ‖Pmode g n x‖ ^ 2 ∂volume := by
    have hp (x : Plane) : complexCoeffField (P F) (n + 1) x =
        Complex.I * (n : ℂ) * Pmode g n x := by
      rw [complexCoeffField_P_shift F hF (n + 1) x]
      have hn : (n + 1) - 1 = n := by omega
      rw [hn]
      change fderiv ℝ (coeffField F n) x (Velocity.e 0) +
        Complex.I * fderiv ℝ (coeffField F n) x (Velocity.e 1) = _
      rw [hderiv n x 0, hderiv n x 1]
      dsimp [Pmode]
      ring
    calc
      ∫ x : Plane, ‖complexCoeffField (P F) (n + 1) x‖ ^ 2 ∂volume =
          ∫ x : Plane, (n : ℝ) ^ 2 * ‖Pmode g n x‖ ^ 2 ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hp x]
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        rw [mul_pow, sq_abs]
      _ = (n : ℝ) ^ 2 * ∫ x : Plane, ‖Pmode g n x‖ ^ 2 ∂volume := by
        rw [integral_const_mul]
  have hreindex :
      (∑' n : ℤ, ∫ x : Plane, ‖complexCoeffField (P F) (n + 1) x‖ ^ 2 ∂volume) =
        ∑' m : ℤ, ∫ x : Plane, ‖complexCoeffField (P F) m x‖ ^ 2 ∂volume := by
    simpa only [Equiv.coe_addRight] using
      (Equiv.addRight (1 : ℤ)).tsum_eq
        (fun m : ℤ => ∫ x : Plane, ‖complexCoeffField (P F) m x‖ ^ 2 ∂volume)
  have hnormPF (x : Plane) : ‖P F x‖ ^ 2 =
      (Velocity.D 0 F x) ^ 2 + (Velocity.D 1 F x) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [P, Complex.normSq]
    ring
  have hD0I : Integrable (fun x : Plane => (Velocity.D 0 F x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Velocity.smooth_D 0 hF).continuous.aestronglyMeasurable).1
      (h.mixed 0)
  have hD1I : Integrable (fun x : Plane => (Velocity.D 1 F x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Velocity.smooth_D 1 hF).continuous.aestronglyMeasurable).1
      (h.mixed 1)
  have hnormInt : ∫ x : Plane, ‖P F x‖ ^ 2 ∂volume =
      (∫ x : Plane, (Velocity.D 0 F x) ^ 2 ∂volume) +
        ∫ x : Plane, (Velocity.D 1 F x) ^ 2 ∂volume := by
    calc
      ∫ x : Plane, ‖P F x‖ ^ 2 ∂volume =
          ∫ x : Plane, (Velocity.D 0 F x) ^ 2 + (Velocity.D 1 F x) ^ 2 ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hnormPF x
      _ = _ := integral_add hD0I hD1I
  have hsum := (complexCoeffField_masses_summable (P F) hPF hPL2).comp_injective
    (Equiv.addRight (1 : ℤ)).injective
  have hw : Summable (fun n : ℤ => (n : ℝ)^2 * ∫ x : Plane, ‖Pmode g n x‖^2 ∂volume) :=
    hsum.congr hpoint
  apply hw.hasSum_iff.mpr
  symm
  calc
    Velocity.planeB 0 1 g / 4 = ∫ x : Plane, ‖P F x‖ ^ 2 ∂volume := by
      unfold Velocity.planeB Velocity.normSq F
      rw [← hnormInt]
      ring
    _ = ∑' m : ℤ, ∫ x : Plane, ‖complexCoeffField (P F) m x‖ ^ 2 ∂volume := hparseval.symm
    _ = ∑' n : ℤ, (n : ℝ) ^ 2 *
          ∫ x : Plane, ‖Pmode g n x‖ ^ 2 ∂volume := by
      rw [← hreindex]
      apply tsum_congr
      intro n
      exact hpoint n

theorem planeB_eq_Pmode_sum (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    Velocity.planeB 0 1 g / 4 =
      ∑' n : ℤ, (n : ℝ) ^ 2 *
        ∫ x : Plane, ‖Pmode g n x‖ ^ 2 ∂volume :=
  (planeB_hasSum g h).tsum_eq.symm

end
end Landau.FourierBridge

