module
public import Sharp.AngleLaw28Balance
public import Sharp.AngleLaw28Grid
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AngleLaw28
open Landau.Dynamics

variable {M : ℝ → Space 2} {ν : Curve 2}

def sineCharacteristic (ν : Curve 2) (k : Space 2) (t : ℝ) : ℝ :=
  pairing (ν t) (sineWave k)

def sineGenerator (M : ℝ → Space 2) (ν : Curve 2) (k : Space 2) (t : ℝ) : ℝ :=
  pairing (ν t) (Landau.Velocity.backward (M t) (sineWave k))

/-- The polar-frequency symbols are the pointwise symbols of the true
two-dimensional Maxwell generator. -/
def cosinePolarSymbol (M k : Space 2) : Space 2 → ℝ := fun v =>
  -(phase (rotateFreq k) v)^2*Real.cos (phase k v) +
    2*phase k v*Real.sin (phase k v) -
      (∑ i, M i*(k i)^2)*Real.cos (phase k v)

def sinePolarSymbol (M k : Space 2) : Space 2 → ℝ := fun v =>
  -(phase (rotateFreq k) v)^2*Real.sin (phase k v) -
    2*phase k v*Real.cos (phase k v) -
      (∑ i, M i*(k i)^2)*Real.sin (phase k v)

theorem cosineGenerator_symbol (k : Space 2) (t : ℝ) :
    cosineGenerator M ν k t =
      pairing (ν t) (cosinePolarSymbol (M t) k) := by
  unfold cosineGenerator cosinePolarSymbol cosineWave
  congr 1
  funext v
  exact backward_cos_wave (M t) k v

theorem sineGenerator_symbol (k : Space 2) (t : ℝ) :
    sineGenerator M ν k t =
      pairing (ν t) (sinePolarSymbol (M t) k) := by
  unfold sineGenerator sinePolarSymbol sineWave
  congr 1
  funext v
  exact backward_sin_wave (M t) k v

/-- Exact integrated Fourier weak equations for the actual `LinearLaw`.
These use its genuine time-dependent physical matrix `M t`; no frozen-matrix
or Gaussian assumption is made. -/
theorem cosine_fourier_weak (h : LinearLaw M ν)
    (hM : ∀ t, 0 ≤ t → Allowed (M t)) (k : Space 2)
    {b : ℝ} (hb : 0 ≤ b) :
    cosineCharacteristic ν k b-cosineCharacteristic ν k 0 =
      ∫ t in Icc (0:ℝ) b, cosineGenerator M ν k t := by
  simpa [cosineCharacteristic,cosineGenerator] using
    (cosine_balance h hM k hb)

theorem sine_fourier_weak (h : LinearLaw M ν)
    (hM : ∀ t, 0 ≤ t → Allowed (M t)) (k : Space 2)
    {b : ℝ} (hb : 0 ≤ b) :
    sineCharacteristic ν k b-sineCharacteristic ν k 0 =
      ∫ t in Icc (0:ℝ) b, sineGenerator M ν k t := by
  simpa [sineCharacteristic,sineGenerator] using
    (sine_balance h hM k hb)

/-- Continuous Fourier generators upgrade the integrated weak balance to
the pointwise time derivative. -/
theorem cosine_fourier_hasDerivAt (h : LinearLaw M ν)
    (hM : ∀ t, 0 ≤ t → Allowed (M t)) (k : Space 2) {t : ℝ} (ht : 0 < t)
    (hG : Continuous (fun u => cosineGenerator M ν k u)) :
    HasDerivAt (fun u => cosineCharacteristic ν k u)
      (cosineGenerator M ν k t) t := by
  have hInt : IntervalIntegrable (fun u => cosineGenerator M ν k u) volume 0 t :=
    hG.intervalIntegrable (0:ℝ) t
  have hI := intervalIntegral.integral_hasDerivAt_right hInt
    hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hlocal : (fun u => cosineCharacteristic ν k u) =ᶠ[𝓝 t]
      (fun u => cosineCharacteristic ν k 0 + ∫ s in (0:ℝ)..u,
        cosineGenerator M ν k s) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hb := cosine_fourier_weak h hM k (le_of_lt hu)
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt hu)] at hb
    dsimp [cosineCharacteristic] at hb ⊢
    linarith
  exact (hI.const_add (cosineCharacteristic ν k 0)).congr_of_eventuallyEq hlocal

theorem sine_fourier_hasDerivAt (h : LinearLaw M ν)
    (hM : ∀ t, 0 ≤ t → Allowed (M t)) (k : Space 2) {t : ℝ} (ht : 0 < t)
    (hG : Continuous (fun u => sineGenerator M ν k u)) :
    HasDerivAt (fun u => sineCharacteristic ν k u)
      (sineGenerator M ν k t) t := by
  have hInt : IntervalIntegrable (fun u => sineGenerator M ν k u) volume 0 t :=
    hG.intervalIntegrable (0:ℝ) t
  have hI := intervalIntegral.integral_hasDerivAt_right hInt
    hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hlocal : (fun u => sineCharacteristic ν k u) =ᶠ[𝓝 t]
      (fun u => sineCharacteristic ν k 0 + ∫ s in (0:ℝ)..u,
        sineGenerator M ν k s) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hb := sine_fourier_weak h hM k (le_of_lt hu)
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt hu)] at hb
    dsimp [sineCharacteristic] at hb ⊢
    linarith
  exact (hI.const_add (sineCharacteristic ν k 0)).congr_of_eventuallyEq hlocal

/-- Joint continuity is the exact hypothesis needed to instantiate the
compact-frequency Euler consistency theorem. -/
def FourierGeneratorContinuous : Prop :=
  Continuous (fun p : ℝ × Space 2 => cosineGenerator M ν p.2 p.1) ∧
    Continuous (fun p : ℝ × Space 2 => sineGenerator M ν p.2 p.1)

/-- The half-line weak balance also holds on every subinterval of the
physical time half-line. -/
theorem cosine_fourier_interval (h : LinearLaw M ν)
    (hM : ∀ t, 0 ≤ t → Allowed (M t))
    (hG : Continuous (fun p : ℝ × Space 2 => cosineGenerator M ν p.2 p.1))
    (k : Space 2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cosineCharacteristic ν k b-cosineCharacteristic ν k a =
      ∫ u in a..b, cosineGenerator M ν k u := by
  have hb := cosine_fourier_weak h hM k (ha.trans hab)
  have haa := cosine_fourier_weak h hM k ha
  have hline : Continuous (fun u : ℝ => cosineGenerator M ν k u) :=
    hG.comp (continuous_id.prodMk continuous_const)
  have hIntb : IntervalIntegrable (fun u : ℝ => cosineGenerator M ν k u) volume 0 b :=
    hline.intervalIntegrable (0:ℝ) b
  have hInta : IntervalIntegrable (fun u : ℝ => cosineGenerator M ν k u) volume 0 a :=
    hline.intervalIntegrable (0:ℝ) a
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (ha.trans hab)] at hb
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha] at haa
  rw [← intervalIntegral.integral_interval_sub_left hIntb hInta]
  linarith

theorem sine_fourier_interval (h : LinearLaw M ν)
    (hM : ∀ t, 0 ≤ t → Allowed (M t))
    (hG : Continuous (fun p : ℝ × Space 2 => sineGenerator M ν p.2 p.1))
    (k : Space 2) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    sineCharacteristic ν k b-sineCharacteristic ν k a =
      ∫ u in a..b, sineGenerator M ν k u := by
  have hb := sine_fourier_weak h hM k (ha.trans hab)
  have haa := sine_fourier_weak h hM k ha
  have hline : Continuous (fun u : ℝ => sineGenerator M ν k u) :=
    hG.comp (continuous_id.prodMk continuous_const)
  have hIntb : IntervalIntegrable (fun u : ℝ => sineGenerator M ν k u) volume 0 b :=
    hline.intervalIntegrable (0:ℝ) b
  have hInta : IntervalIntegrable (fun u : ℝ => sineGenerator M ν k u) volume 0 a :=
    hline.intervalIntegrable (0:ℝ) a
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (ha.trans hab)] at hb
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha] at haa
  rw [← intervalIntegral.integral_interval_sub_left hIntb hInta]
  linarith

/-- Compact-frequency Euler consistency only uses the physical half-line
weak balance. This form is suitable for the actual `LinearLaw`, whose
evolution equation is specified for nonnegative times. -/
theorem weakEuler_nonneg_uniform {K : Type*} [MetricSpace K] {S : Set K}
    (hS : IsCompact S) {T : ℝ}
    (F G : ℝ → K → ℝ)
    (hG : Continuous (fun p : ℝ × K => G p.1 p.2))
    (hbal : ∀ a b, 0 ≤ a → a ≤ b → ∀ x ∈ S,
      F b x-F a x = ∫ u in a..b, G u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ a h x, a ∈ Icc (0:ℝ) T → 0 < h → h < η →
      a+h ≤ T → x ∈ S →
        |F (a+h) x-F a x-h*G a x| ≤ ε*h := by
  let A : Set (ℝ × K) := Icc (0:ℝ) T ×ˢ S
  have hA : IsCompact A := by
    dsimp [A]
    exact isCompact_Icc.prod hS
  have hu := hA.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨η,hη,?_⟩
  intro a h x ha hh hsmall hend hx
  have hline : Continuous (fun u : ℝ => G u x) :=
    hG.comp (continuous_id.prodMk continuous_const)
  have hlineInt : IntervalIntegrable (fun u : ℝ => G u x) volume a (a+h) :=
    hline.intervalIntegrable _ _
  have hconstInt : IntervalIntegrable (fun _ : ℝ => G a x) volume a (a+h) :=
    intervalIntegrable_const
  have hconst : ∫ u in a..a+h, G a x = h*G a x := by
    rw [intervalIntegral.integral_const]
    simp
  have hrepr : F (a+h) x-F a x-h*G a x =
      ∫ u in a..a+h, G u x-G a x := by
    rw [hbal a (a+h) ha.1 (by linarith) x hx, ← hconst,
      ← intervalIntegral.integral_sub hlineInt hconstInt]
  have hpoint : ∀ u ∈ uIoc a (a+h),
      ‖G u x-G a x‖ ≤ ε := by
    intro u hu'
    rw [uIoc_of_le (by linarith : a ≤ a+h)] at hu'
    have hu0 : u ∈ Icc (0:ℝ) T :=
      ⟨ha.1.trans (le_of_lt hu'.1),hu'.2.trans hend⟩
    have haA : (a,x) ∈ A := ⟨ha,hx⟩
    have huA : (u,x) ∈ A := ⟨hu0,hx⟩
    have hdist : dist (u,x) (a,x) < η := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self,
        max_eq_left (abs_nonneg (u-a)),
        abs_of_nonneg (sub_nonneg.mpr (le_of_lt hu'.1))]
      linarith [hu'.2,hsmall]
    have hc := hclose (u,x) huA (a,x) haA hdist
    rw [Real.norm_eq_abs]
    simpa only [Real.dist_eq] using hc.le
  have hIntBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=ε) hpoint
  calc
    |F (a+h) x-F a x-h*G a x| =
        ‖∫ u in a..a+h, G u x-G a x‖ := by rw [hrepr,Real.norm_eq_abs]
    _ ≤ ε*|(a+h)-a| := hIntBound
    _ = ε*h := by rw [show (a+h)-a=h by ring,abs_of_pos hh]

/-- Actual cosine characteristic of `LinearLaw` has a uniform first-order
Euler remainder on compact Fourier sets once its physical generator is
jointly continuous. -/
theorem cosine_actual_euler_uniform {S : Set (Space 2)} (hS : IsCompact S)
    {T : ℝ} (h : LinearLaw M ν)
    (hM : ∀ t, 0 ≤ t → Allowed (M t))
    (hG : Continuous (fun p : ℝ × Space 2 => cosineGenerator M ν p.2 p.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ a step k, a ∈ Icc (0:ℝ) T → 0 < step → step < η →
      a+step ≤ T → k ∈ S →
        |cosineCharacteristic ν k (a+step)-cosineCharacteristic ν k a -
          step*cosineGenerator M ν k a| ≤ ε*step := by
  simpa using weakEuler_nonneg_uniform (T := T) hS
    (fun t k => cosineCharacteristic ν k t) (fun t k => cosineGenerator M ν k t)
    hG (fun a b ha hab k hk => cosine_fourier_interval h hM hG k ha hab) hε

/-- Sine counterpart of `cosine_actual_euler_uniform`. -/
theorem sine_actual_euler_uniform {S : Set (Space 2)} (hS : IsCompact S)
    {T : ℝ} (h : LinearLaw M ν)
    (hM : ∀ t, 0 ≤ t → Allowed (M t))
    (hG : Continuous (fun p : ℝ × Space 2 => sineGenerator M ν p.2 p.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ a step k, a ∈ Icc (0:ℝ) T → 0 < step → step < η →
      a+step ≤ T → k ∈ S →
        |sineCharacteristic ν k (a+step)-sineCharacteristic ν k a -
          step*sineGenerator M ν k a| ≤ ε*step := by
  simpa using weakEuler_nonneg_uniform (T := T) hS
    (fun t k => sineCharacteristic ν k t) (fun t k => sineGenerator M ν k t)
    hG (fun a b ha hab k hk => sine_fourier_interval h hM hG k ha hab) hε

end AngleLaw28

end
end Landau.Sharp
