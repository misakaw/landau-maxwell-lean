module

public import Landau.SignalIncrement
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section

/-! A normalized scalar projection of the channel noise has Gaussian increments.
The increment formula is proved against every bounded cylinder observable from
the past, so it can be reused for finite-dimensional laws and independence. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open WithLp
open scoped ENNReal NNReal ContDiff
open scoped RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} [NeZero d]

namespace Experiment

/-- A weighted sum of past signal phases, on the raw record space. -/
def phasePrefix (u : Load d) (τ : ℕ → ℝ≥0) (c : ℕ → ℝ) (k : ℕ)
    (r : Records d) : ℝ :=
  ∑ j ∈ Finset.range k, c j * signalPhase u (τ j : ℝ) (τ (j+1) : ℝ) r

theorem signalPhase_known (u : Load d) (s t : ℝ) (hst : s ≤ t) :
    Known t (signalPhase u s t) := by
  intro v w hvw
  unfold signalPhase
  apply Finset.sum_congr rfl
  intro a ha
  have h₁ : driver a t v = driver a t w := by
    apply hvw (meter a, t, 0) le_rfl
  have h₂ : driver a s v = driver a s w := by
    apply hvw (meter a, s, 0) hst
  rw [h₁, h₂]

theorem signalPhase_scale (u : Load d) (c s t : ℝ) (r : Records d) :
    signalPhase (fun a => c * u a) s t r = c * signalPhase u s t r := by
  unfold signalPhase
  calc
    ∑ a, c * u a * (driver a t r - driver a s r) =
        ∑ a, c * (u a * (driver a t r - driver a s r)) := by
          apply Finset.sum_congr rfl
          intro a ha
          ring
    _ = c * ∑ a, u a * (driver a t r - driver a s r) := by
      symm
      exact Finset.mul_sum _ _ _

theorem phasePrefix_cylinder (u : Load d) (τ : ℕ → ℝ≥0) (c : ℕ → ℝ) (k : ℕ) :
    Cylinder (phasePrefix u τ c k) := by
  classical
  unfold phasePrefix
  simpa using Cylinder.sum (Finset.range k) (fun j hj =>
    (Cylinder.const (c j)).mul (phase_cylinder u (τ j) (τ (j+1))))

theorem phasePrefix_known (u : Load d) (τ : ℕ → ℝ≥0) (c : ℕ → ℝ) (k : ℕ)
    (hτ : Monotone τ) : Known (τ k : ℝ) (phasePrefix u τ c k) := by
  classical
  intro v w hvw
  unfold phasePrefix
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j + 1 ≤ k := by simpa using Finset.mem_range.mp hj
  have hle : (τ (j+1) : ℝ) ≤ τ k := by exact_mod_cast hτ hjk
  have hphase := signalPhase_known u (τ j) (τ (j+1)) (by exact_mod_cast hτ (Nat.le_succ j))
  have hphase' : Known (τ k : ℝ) (signalPhase u (τ j) (τ (j+1))) := by
    intro x y hxy
    apply hphase x y
    intro p hp
    exact hxy p (hp.trans hle)
  rw [hphase' v w hvw]

theorem phasePrefix_succ (u : Load d) (τ : ℕ → ℝ≥0) (c : ℕ → ℝ) (k : ℕ)
    (r : Records d) :
    phasePrefix u τ c (k+1) r = phasePrefix u τ c k r +
      signalPhase (fun a => c k * u a) (τ k) (τ (k+1)) r := by
  simp [phasePrefix, signalPhase_scale, Finset.sum_range_succ]

/-- The scalar projection of all channel noises along a deterministic load. -/
def projectedNoise (E : Experiment d) (u : Load d) (t : ℝ≥0) (w : Records d) : ℝ :=
  ∑ a, u a * E.noise a t w

end Experiment

namespace Experiment

@[fun_prop] theorem projectedNoise_meas (E : Experiment d) (u : Load d) (t : ℝ≥0) :
    Measurable (E.projectedNoise u t) := by
  classical
  unfold Experiment.projectedNoise
  apply Finset.measurable_sum
  intro a ha
  exact measurable_const.mul (E.noise_meas a t)

theorem signalPhase_projectedNoise (E : Experiment d) (u : Load d) (c : ℝ)
    (s t : ℝ≥0) (w : Records d) :
    signalPhase (fun a => c * u a) s t (E.obs w) =
      c * (E.projectedNoise u t w - E.projectedNoise u s w) := by
  classical
  unfold signalPhase Experiment.projectedNoise Experiment.noise
  calc
    ∑ a, c * u a * (driver a (t : ℝ) (E.obs w) - driver a (s : ℝ) (E.obs w)) =
        ∑ a, (c * (u a * driver a (t : ℝ) (E.obs w)) -
          c * (u a * driver a (s : ℝ) (E.obs w))) := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
    _ = (∑ a, c * (u a * driver a (t : ℝ) (E.obs w))) -
        ∑ a, c * (u a * driver a (s : ℝ) (E.obs w)) := by
          rw [Finset.sum_sub_distrib]
    _ = c * (∑ a, u a * driver a (t : ℝ) (E.obs w)) -
        c * (∑ a, u a * driver a (s : ℝ) (E.obs w)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = c * ((∑ a, u a * driver a (t : ℝ) (E.obs w)) -
        ∑ a, u a * driver a (s : ℝ) (E.obs w)) := by ring

omit [NeZero d] in
theorem uniform_scaled_sq [Nonempty (Channel d)] (u : Load d) (c : ℝ)
    (hu : uniform (fun a => (u a)^2) = 1) :
    uniform (fun a => (c * u a)^2) = c^2 := by
  calc
    uniform (fun a => (c * u a)^2) = uniform (fun a => c^2 * (u a)^2) := by
      congr 1
      funext a
      ring
    _ = c^2 * uniform (fun a => (u a)^2) := uniform_mul _ _
    _ = c^2 := by rw [hu, mul_one]

/-- Conditional cosine transform of a projected increment. The test may depend
on any finite collection of observations through time `s`. -/
theorem cos_projected_increment (E : Experiment d) (u : Load d) (hu : uniform (fun a => (u a)^2) = 1)
    (s t : ℝ≥0) {G : Records d → ℝ} {C : ℝ} (hG : Cylinder G) (hK : Known (s : ℝ) G)
    (hC : ∀ r, ‖G r‖ ≤ C) (hst : s ≤ t) (c : ℝ) :
    (∫ w, G (E.obs w) * Real.cos (c * (E.projectedNoise u t w - E.projectedNoise u s w)) ∂E.P) =
      (∫ w, G (E.obs w) ∂E.P) * Real.exp (-((t : ℝ) - s) * c^2 / 2) := by
  have he := E.cos_increment hG hK hC s.2 (show (s : ℝ) ≤ t from hst) (fun a => c * u a)
  calc
    (∫ w, G (E.obs w) * Real.cos (c * (E.projectedNoise u t w - E.projectedNoise u s w)) ∂E.P) =
        ∫ w, G (E.obs w) * Real.cos (signalPhase (fun a => c * u a) s t (E.obs w)) ∂E.P := by
          apply integral_congr_ae
          filter_upwards [] with w
          rw [← signalPhase_projectedNoise E u c s t w]
    _ = (∫ w, G (E.obs w) ∂E.P) *
        Real.exp ((t - s) * (-uniform (fun a => (c * u a)^2) / 2)) := he
    _ = (∫ w, G (E.obs w) ∂E.P) * Real.exp (-((t : ℝ) - s) * c^2 / 2) := by
          rw [uniform_scaled_sq u c hu]
          congr 1
          ring_nf

/-- Conditional sine transform of a projected increment. -/
theorem sin_projected_increment (E : Experiment d) (u : Load d)
    (s t : ℝ≥0) {G : Records d → ℝ} {C : ℝ} (hG : Cylinder G) (hK : Known (s : ℝ) G)
    (hC : ∀ r, ‖G r‖ ≤ C) (hst : s ≤ t) (c : ℝ) :
    (∫ w, G (E.obs w) * Real.sin (c * (E.projectedNoise u t w - E.projectedNoise u s w)) ∂E.P) = 0 := by
  have he := E.sin_increment hG hK hC s.2 (show (s : ℝ) ≤ t from hst) (fun a => c * u a)
  calc
    (∫ w, G (E.obs w) * Real.sin (c * (E.projectedNoise u t w - E.projectedNoise u s w)) ∂E.P) =
        ∫ w, G (E.obs w) * Real.sin (signalPhase (fun a => c * u a) s t (E.obs w)) ∂E.P := by
          apply integral_congr_ae
          filter_upwards [] with w
          rw [← signalPhase_projectedNoise E u c s t w]
    _ = 0 := he

theorem integrable_mul_unitBounds (E : Experiment d) {f g : Records d → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ w, |f w| ≤ 1) (hg₁ : ∀ w, |g w| ≤ 1) :
    Integrable (fun w => f w * g w) E.P := by
  apply Integrable.of_bound (hf.mul hg).aestronglyMeasurable 1
  filter_upwards [] with w
  change |f w * g w| ≤ 1
  rw [abs_mul]
  calc
    |f w| * |g w| ≤ 1 * |g w| := mul_le_mul_of_nonneg_right (hf₁ w) (abs_nonneg _)
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hg₁ w) (by norm_num)
    _ = 1 := by norm_num

theorem phasePrefix_expectation (E : Experiment d) (u : Load d)
    (hu : uniform (fun a => (u a)^2) = 1) (τ : ℕ → ℝ≥0) (c : ℕ → ℝ)
    (hτ : Monotone τ) (k : ℕ) :
    (∫ w, Real.cos (phasePrefix u τ c k (E.obs w)) ∂E.P =
      ∏ j ∈ Finset.range k,
        Real.exp (-((τ (j+1) : ℝ) - τ j) * (c j)^2 / 2)) ∧
    (∫ w, Real.sin (phasePrefix u τ c k (E.obs w)) ∂E.P = 0) := by
  induction k with
  | zero => simp [phasePrefix]
  | succ k ih =>
    let A : Records d → ℝ := phasePrefix u τ c k
    let δ : Records d → ℝ := signalPhase (fun a => c k * u a) (τ k) (τ (k+1))
    let Gc : Records d → ℝ := fun r => Real.cos (A r)
    let Gs : Records d → ℝ := fun r => Real.sin (A r)
    let q : ℝ := Real.exp (-((τ (k+1) : ℝ) - τ k) * (c k)^2 / 2)
    have hτk : τ k ≤ τ (k+1) := hτ (Nat.le_succ k)
    have hA : Cylinder A := phasePrefix_cylinder u τ c k
    have hAk : Known (τ k : ℝ) A := phasePrefix_known u τ c k hτ
    have hGc : Cylinder Gc := by
      simpa [Gc, A] using hA.comp Real.continuous_cos
    have hGs : Cylinder Gs := by
      simpa [Gs, A] using hA.comp Real.continuous_sin
    have hKc : Known (τ k : ℝ) Gc := hAk.comp Real.cos
    have hKs : Known (τ k : ℝ) Gs := hAk.comp Real.sin
    have hCcos : ∀ r, ‖Gc r‖ ≤ 1 := fun r => by
      simp only [Gc]
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have hCsin : ∀ r, ‖Gs r‖ ≤ 1 := fun r => by
      simp only [Gs]
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have hδ : Cylinder δ := phase_cylinder (fun a => c k * u a) (τ k) (τ (k+1))
    have hδm : Measurable (fun w => δ (E.obs w)) := hδ.measurable.comp E.meas
    have hGcm : Measurable (fun w => Gc (E.obs w)) := hGc.measurable.comp E.meas
    have hGsm : Measurable (fun w => Gs (E.obs w)) := hGs.measurable.comp E.meas
    have hδcos : Measurable (fun w => Real.cos (δ (E.obs w))) :=
      Real.continuous_cos.measurable.comp hδm
    have hδsin : Measurable (fun w => Real.sin (δ (E.obs w))) :=
      Real.continuous_sin.measurable.comp hδm
    have hfcc : Integrable (fun w => Gc (E.obs w) * Real.cos (δ (E.obs w))) E.P :=
      E.integrable_mul_unitBounds hGcm hδcos (fun w => by
        simpa [Real.norm_eq_abs] using hCcos (E.obs w)) (fun w => Real.abs_cos_le_one _)
    have hfcs : Integrable (fun w => Gc (E.obs w) * Real.sin (δ (E.obs w))) E.P :=
      E.integrable_mul_unitBounds hGcm hδsin (fun w => by
        simpa [Real.norm_eq_abs] using hCcos (E.obs w)) (fun w => Real.abs_sin_le_one _)
    have hfsc : Integrable (fun w => Gs (E.obs w) * Real.cos (δ (E.obs w))) E.P :=
      E.integrable_mul_unitBounds hGsm hδcos (fun w => by
        simpa [Real.norm_eq_abs] using hCsin (E.obs w)) (fun w => Real.abs_cos_le_one _)
    have hfss : Integrable (fun w => Gs (E.obs w) * Real.sin (δ (E.obs w))) E.P :=
      E.integrable_mul_unitBounds hGsm hδsin (fun w => by
        simpa [Real.norm_eq_abs] using hCsin (E.obs w)) (fun w => Real.abs_sin_le_one _)
    have hcc := E.cos_projected_increment u hu (τ k) (τ (k+1)) hGc hKc hCcos hτk (c k)
    have hcs := E.sin_projected_increment u (τ k) (τ (k+1)) hGc hKc hCcos hτk (c k)
    have hsc := E.cos_projected_increment u hu (τ k) (τ (k+1)) hGs hKs hCsin hτk (c k)
    have hss := E.sin_projected_increment u (τ k) (τ (k+1)) hGs hKs hCsin hτk (c k)
    have hcc' : ∫ w, Gc (E.obs w) * Real.cos (δ (E.obs w)) ∂E.P =
        (∫ w, Gc (E.obs w) ∂E.P) * q := by
      calc
        _ = ∫ w, Gc (E.obs w) * Real.cos
            (c k * (E.projectedNoise u (τ (k+1)) w - E.projectedNoise u (τ k) w)) ∂E.P := by
              apply integral_congr_ae
              filter_upwards [] with w
              rw [← signalPhase_projectedNoise E u (c k) (τ k) (τ (k+1)) w]
        _ = (∫ w, Gc (E.obs w) ∂E.P) * q := by
              simpa [q] using hcc
    have hcs' : ∫ w, Gc (E.obs w) * Real.sin (δ (E.obs w)) ∂E.P = 0 := by
      calc
        _ = ∫ w, Gc (E.obs w) * Real.sin
            (c k * (E.projectedNoise u (τ (k+1)) w - E.projectedNoise u (τ k) w)) ∂E.P := by
              apply integral_congr_ae
              filter_upwards [] with w
              rw [← signalPhase_projectedNoise E u (c k) (τ k) (τ (k+1)) w]
        _ = 0 := hcs
    have hsc' : ∫ w, Gs (E.obs w) * Real.cos (δ (E.obs w)) ∂E.P =
        (∫ w, Gs (E.obs w) ∂E.P) * q := by
      calc
        _ = ∫ w, Gs (E.obs w) * Real.cos
            (c k * (E.projectedNoise u (τ (k+1)) w - E.projectedNoise u (τ k) w)) ∂E.P := by
              apply integral_congr_ae
              filter_upwards [] with w
              rw [← signalPhase_projectedNoise E u (c k) (τ k) (τ (k+1)) w]
        _ = (∫ w, Gs (E.obs w) ∂E.P) * q := by
              simpa [q] using hsc
    have hss' : ∫ w, Gs (E.obs w) * Real.sin (δ (E.obs w)) ∂E.P = 0 := by
      calc
        _ = ∫ w, Gs (E.obs w) * Real.sin
            (c k * (E.projectedNoise u (τ (k+1)) w - E.projectedNoise u (τ k) w)) ∂E.P := by
              apply integral_congr_ae
              filter_upwards [] with w
              rw [← signalPhase_projectedNoise E u (c k) (τ k) (τ (k+1)) w]
        _ = 0 := hss
    have hGsint : ∫ w, Gs (E.obs w) ∂E.P = 0 := by simpa [Gs, A] using ih.2
    constructor
    · calc
        ∫ w, Real.cos (phasePrefix u τ c (k+1) (E.obs w)) ∂E.P =
            ∫ w, (Gc (E.obs w) * Real.cos (δ (E.obs w)) -
              Gs (E.obs w) * Real.sin (δ (E.obs w))) ∂E.P := by
                apply integral_congr_ae
                filter_upwards [] with w
                simp [Gc, Gs, A, δ, phasePrefix_succ, Real.cos_add]
        _ = (∫ w, Gc (E.obs w) * Real.cos (δ (E.obs w)) ∂E.P) -
            ∫ w, Gs (E.obs w) * Real.sin (δ (E.obs w)) ∂E.P := integral_sub hfcc hfss
        _ = (∫ w, Gc (E.obs w) ∂E.P) * q := by rw [hcc', hss', sub_zero]
        _ = (∏ j ∈ Finset.range k,
              Real.exp (-((τ (j+1) : ℝ) - τ j) * (c j)^2 / 2)) * q := by rw [ih.1]
        _ = ∏ j ∈ Finset.range (k+1),
              Real.exp (-((τ (j+1) : ℝ) - τ j) * (c j)^2 / 2) := by
                simp [q, Finset.prod_range_succ]
    · calc
        ∫ w, Real.sin (phasePrefix u τ c (k+1) (E.obs w)) ∂E.P =
            ∫ w, (Gs (E.obs w) * Real.cos (δ (E.obs w)) +
              Gc (E.obs w) * Real.sin (δ (E.obs w))) ∂E.P := by
                apply integral_congr_ae
                filter_upwards [] with w
                simp [Gc, Gs, A, δ, phasePrefix_succ, Real.sin_add]
        _ = (∫ w, Gs (E.obs w) * Real.cos (δ (E.obs w)) ∂E.P) +
            ∫ w, Gc (E.obs w) * Real.sin (δ (E.obs w)) ∂E.P := integral_add hfsc hfcs
        _ = 0 := by rw [hsc', hcs', hGsint, zero_mul, zero_add]

theorem phasePrefix_fin (u : Load d) (n : ℕ) (t : Fin (n+1) → ℝ≥0)
    (θ : Fin n → ℝ) (w : Records d) :
    phasePrefix u (fun j => t ⟨min j n, by omega⟩)
      (fun j => if h : j < n then θ ⟨j, h⟩ else 0) n w =
    ∑ i : Fin n, θ i * signalPhase u (t i.castSucc) (t i.succ) w := by
  classical
  unfold phasePrefix
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hθ : (if h : i.val < n then θ ⟨i.val, h⟩ else 0) = θ i := by simp [i.is_lt]
  have ht₀ : (⟨min i.val n, by omega⟩ : Fin (n+1)) = i.castSucc := by
    apply Fin.ext
    simp
  have ht₁ : (⟨min (i.val+1) n, by omega⟩ : Fin (n+1)) = i.succ := by
    apply Fin.ext
    simp
  dsimp only
  rw [hθ, ht₀, ht₁]

theorem phasePrefix_charIntegral (E : Experiment d) (u : Load d)
    (hu : uniform (fun a => (u a)^2) = 1) (τ : ℕ → ℝ≥0) (c : ℕ → ℝ)
    (hτ : Monotone τ) (k : ℕ) :
    ∫ w, Complex.exp (phasePrefix u τ c k (E.obs w) * Complex.I) ∂E.P =
      Complex.ofReal (∏ j ∈ Finset.range k,
        Real.exp (-((τ (j+1) : ℝ) - τ j) * (c j)^2 / 2)) := by
  have hphase : Cylinder (phasePrefix u τ c k) := phasePrefix_cylinder u τ c k
  have hphaseM : Measurable (fun w => phasePrefix u τ c k (E.obs w)) :=
    hphase.measurable.comp E.meas
  have hcosM : Measurable (fun w => (Real.cos (phasePrefix u τ c k (E.obs w)) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp hphaseM)
  have hsinM : Measurable
      (fun w => (Real.sin (phasePrefix u τ c k (E.obs w)) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sin.measurable.comp hphaseM)).mul measurable_const
  have hcos : Integrable
      (fun w => (Real.cos (phasePrefix u τ c k (E.obs w)) : ℂ)) E.P := by
    apply Integrable.of_bound hcosM.aestronglyMeasurable 1
    filter_upwards [] with w
    calc
      ‖(Real.cos (phasePrefix u τ c k (E.obs w)) : ℂ)‖ =
          |Real.cos (phasePrefix u τ c k (E.obs w))| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 := Real.abs_cos_le_one _
  have hsin : Integrable
      (fun w => (Real.sin (phasePrefix u τ c k (E.obs w)) : ℂ) * Complex.I) E.P := by
    apply Integrable.of_bound hsinM.aestronglyMeasurable 1
    filter_upwards [] with w
    calc
      ‖(Real.sin (phasePrefix u τ c k (E.obs w)) : ℂ) * Complex.I‖ =
          |Real.sin (phasePrefix u τ c k (E.obs w))| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 := Real.abs_sin_le_one _
  have hexp := E.phasePrefix_expectation u hu τ c hτ k
  calc
    ∫ w, Complex.exp (phasePrefix u τ c k (E.obs w) * Complex.I) ∂E.P =
        ∫ w, (Real.cos (phasePrefix u τ c k (E.obs w)) : ℂ) +
          (Real.sin (phasePrefix u τ c k (E.obs w)) : ℂ) * Complex.I ∂E.P := by
            apply integral_congr_ae
            filter_upwards [] with w
            rw [Complex.exp_ofReal_mul_I]
    _ = (∫ w, (Real.cos (phasePrefix u τ c k (E.obs w)) : ℂ) ∂E.P) +
          ∫ w, (Real.sin (phasePrefix u τ c k (E.obs w)) : ℂ) * Complex.I ∂E.P :=
            integral_add hcos hsin
    _ = Complex.ofReal (∫ w, Real.cos (phasePrefix u τ c k (E.obs w)) ∂E.P) +
          Complex.ofReal (∫ w, Real.sin (phasePrefix u τ c k (E.obs w)) ∂E.P) * Complex.I := by
            rw [integral_complex_ofReal, integral_mul_const, integral_complex_ofReal]
    _ = Complex.ofReal (∏ j ∈ Finset.range k,
          Real.exp (-((τ (j+1) : ℝ) - τ j) * (c j)^2 / 2)) := by
          rw [hexp.1, hexp.2]
          simp


/-- The projected process inherits continuous paths from the meter models. -/
theorem projectedNoise_continuous_ae (E : Experiment d) (u : Load d)
    (hpaths : E.ContinuousPaths) :
    ∀ᵐ w ∂E.P, Continuous (fun t : ℝ≥0 => E.projectedNoise u t w) := by
  have hmeters : ∀ a : Channel d, ∀ᵐ w ∂E.P,
      Continuous (fun t : ℝ≥0 => E.path (meter a) t w 0) := by
    intro a
    filter_upwards [ae_of_all E.P (fun w => hpaths (meter a) w)] with w hw
    have h : Continuous (fun t : ℝ≥0 => E.path (meter a) (t : ℝ) w) :=
      hw.comp_continuous NNReal.continuous_coe (fun t => t.2)
    exact (continuous_apply 0).comp h
  filter_upwards [ae_all_iff.mpr hmeters] with w hw
  unfold Experiment.projectedNoise
  exact continuous_finsetSum _ fun a _ => (hw a).const_mul (u a)

theorem projectedNoise_zero_ae (E : Experiment d) (u : Load d) :
    ∀ᵐ w ∂E.P, E.projectedNoise u 0 w = 0 := by
  filter_upwards [ae_all_iff.mpr fun a => E.noise_zero a] with w hw
  unfold Experiment.projectedNoise
  simp [hw]

theorem projectedNoise_cos_law (E : Experiment d) (u : Load d)
    (hu : uniform (fun a => (u a)^2) = 1) (t : ℝ≥0) (c : ℝ) :
    ∫ w, Real.cos (c * E.projectedNoise u t w) ∂E.P =
      Real.exp (- (t : ℝ) * c^2 / 2) := by
  have h := E.cos_projected_increment u hu 0 t (G := fun _ : Records d => (1 : ℝ)) (C := 1)
    (Cylinder.const 1) (Known.constant 1 0) (fun _ => by norm_num) (by positivity) c
  have hzero := E.projectedNoise_zero_ae u
  calc
    ∫ w, Real.cos (c * E.projectedNoise u t w) ∂E.P =
        ∫ w, Real.cos (c * (E.projectedNoise u t w - E.projectedNoise u 0 w)) ∂E.P := by
          apply integral_congr_ae
          filter_upwards [hzero] with w hw
          rw [hw, sub_zero]
    _ = Real.exp (- (t : ℝ) * c^2 / 2) := by simpa using h

theorem projectedNoise_sin_law (E : Experiment d) (u : Load d) (t : ℝ≥0) (c : ℝ) :
    ∫ w, Real.sin (c * E.projectedNoise u t w) ∂E.P = 0 := by
  have h := E.sin_projected_increment u 0 t (G := fun _ : Records d => (1 : ℝ)) (C := 1)
    (Cylinder.const 1) (Known.constant 1 0) (fun _ => by norm_num) (by positivity) c
  have hzero := E.projectedNoise_zero_ae u
  calc
    ∫ w, Real.sin (c * E.projectedNoise u t w) ∂E.P =
        ∫ w, Real.sin (c * (E.projectedNoise u t w - E.projectedNoise u 0 w)) ∂E.P := by
          apply integral_congr_ae
          filter_upwards [hzero] with w hw
          rw [hw, sub_zero]
    _ = 0 := by simpa using h

theorem projectedNoise_charFun (E : Experiment d) (u : Load d)
    (hu : uniform (fun a => (u a)^2) = 1) (t : ℝ≥0) (c : ℝ) :
    charFun (E.P.map (E.projectedNoise u t)) c = Complex.exp (- (t : ℝ) * c^2 / 2) := by
  have hc := E.projectedNoise_cos_law u hu t c
  have hs := E.projectedNoise_sin_law u t c
  have hX := E.projectedNoise_meas u t
  have hci : Integrable (fun w => (Real.cos (c * E.projectedNoise u t w) : ℂ)) E.P := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [] with w
    calc
      ‖(Real.cos (c * E.projectedNoise u t w) : ℂ)‖ =
          |Real.cos (c * E.projectedNoise u t w)| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 := Real.abs_cos_le_one _
  have hsi : Integrable (fun w => (Real.sin (c * E.projectedNoise u t w) : ℂ) * Complex.I) E.P := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [] with w
    calc
      ‖(Real.sin (c * E.projectedNoise u t w) : ℂ) * Complex.I‖ =
          |Real.sin (c * E.projectedNoise u t w)| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 := Real.abs_sin_le_one _
  rw [charFun_apply_real, integral_map (E.projectedNoise_meas u t).aemeasurable (by fun_prop)]
  calc
    ∫ w, Complex.exp (c * E.projectedNoise u t w * Complex.I) ∂E.P =
        ∫ w, (Real.cos (c * E.projectedNoise u t w) : ℂ) +
          (Real.sin (c * E.projectedNoise u t w) : ℂ) * Complex.I ∂E.P := by
            apply integral_congr_ae
            filter_upwards [] with w
            rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I]
    _ = (∫ w, (Real.cos (c * E.projectedNoise u t w) : ℂ) ∂E.P) +
          ∫ w, (Real.sin (c * E.projectedNoise u t w) : ℂ) * Complex.I ∂E.P :=
            integral_add hci hsi
    _ = Complex.ofReal (∫ w, Real.cos (c * E.projectedNoise u t w) ∂E.P) +
          Complex.ofReal (∫ w, Real.sin (c * E.projectedNoise u t w) ∂E.P) * Complex.I := by
            rw [integral_complex_ofReal, integral_mul_const, integral_complex_ofReal]
    _ = Complex.exp (- (t : ℝ) * c^2 / 2) := by rw [hc, hs]; simp

theorem projectedIncrement_charFun (E : Experiment d) (u : Load d)
    (hu : uniform (fun a => (u a)^2) = 1) (s t : ℝ≥0) (hst : s ≤ t) (c : ℝ) :
    charFun (E.P.map (fun w => E.projectedNoise u t w - E.projectedNoise u s w)) c =
      Complex.exp (-((t : ℝ) - s) * c^2 / 2) := by
  let f : Records d → ℝ := fun w => E.projectedNoise u t w - E.projectedNoise u s w
  have hf : Measurable f := (E.projectedNoise_meas u t).sub (E.projectedNoise_meas u s)
  have hc : ∫ w, Real.cos (c * f w) ∂E.P =
      Real.exp (-((t : ℝ) - s) * c^2 / 2) := by
    have h := E.cos_projected_increment u hu s t (G := fun _ : Records d => (1 : ℝ)) (C := 1)
      (Cylinder.const 1) (Known.constant 1 s) (fun _ => by norm_num) hst c
    simpa [f] using h
  have hs : ∫ w, Real.sin (c * f w) ∂E.P = 0 := by
    have h := E.sin_projected_increment u s t (G := fun _ : Records d => (1 : ℝ)) (C := 1)
      (Cylinder.const 1) (Known.constant 1 s) (fun _ => by norm_num) hst c
    simpa [f] using h
  have hcf : Measurable (fun w => c * f w) := measurable_const.mul hf
  have hci : Integrable (fun w => (Real.cos (c * f w) : ℂ)) E.P := by
    apply Integrable.of_bound
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp hcf)).aestronglyMeasurable 1
    filter_upwards [] with w
    calc
      ‖(Real.cos (c * f w) : ℂ)‖ = |Real.cos (c * f w)| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 := Real.abs_cos_le_one _
  have hsi : Integrable (fun w => (Real.sin (c * f w) : ℂ) * Complex.I) E.P := by
    apply Integrable.of_bound
      ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp hcf)).mul
        measurable_const).aestronglyMeasurable 1
    filter_upwards [] with w
    calc
      ‖(Real.sin (c * f w) : ℂ) * Complex.I‖ = |Real.sin (c * f w)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 := Real.abs_sin_le_one _
  rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop)]
  calc
    ∫ w, Complex.exp (c * f w * Complex.I) ∂E.P =
        ∫ w, (Real.cos (c * f w) : ℂ) + (Real.sin (c * f w) : ℂ) * Complex.I ∂E.P := by
            apply integral_congr_ae
            filter_upwards [] with w
            rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I]
    _ = (∫ w, (Real.cos (c * f w) : ℂ) ∂E.P) +
          ∫ w, (Real.sin (c * f w) : ℂ) * Complex.I ∂E.P := integral_add hci hsi
    _ = Complex.ofReal (∫ w, Real.cos (c * f w) ∂E.P) +
          Complex.ofReal (∫ w, Real.sin (c * f w) ∂E.P) * Complex.I := by
            rw [integral_complex_ofReal, integral_mul_const, integral_complex_ofReal]
    _ = Complex.exp (-((t : ℝ) - s) * c^2 / 2) := by rw [hc, hs]; simp

theorem projectedNoise_hasIndepIncrements (E : Experiment d) (u : Load d)
    (hu : uniform (fun a => (u a)^2) = 1) :
    HasIndepIncrements (E.projectedNoise u) E.P := by
  intro n times htimes
  let X : Fin n → Records d → ℝ := fun i w =>
    E.projectedNoise u (times i.succ) w - E.projectedNoise u (times i.castSucc) w
  have hXmeas : ∀ i, Measurable (X i) := by
    intro i
    exact (E.projectedNoise_meas u (times i.succ)).sub (E.projectedNoise_meas u (times i.castSucc))
  have hX : ∀ i, AEMeasurable (X i) E.P := fun i => (hXmeas i).aemeasurable
  have hY : Measurable (fun w => toLp 2 (X · w)) := by
    fun_prop
  let τ : ℕ → ℝ≥0 := fun j => times ⟨min j n, by omega⟩
  have hτ : Monotone τ := by
    intro a b hab
    apply htimes
    apply Fin.mk_le_mk.mpr
    omega
  have hchar : ∀ θ : PiLp 2 (fun _ : Fin n => ℝ),
      charFun (E.P.map (fun w => toLp 2 (X · w))) θ =
        ∏ i, charFun (E.P.map (X i)) (θ i) := by
    intro θ
    let coeff : ℕ → ℝ := fun j => if hj : j < n then θ ⟨j, hj⟩ else 0
    have hinner (w : Records d) :
        (∑ i : Fin n, (X i w) * θ i) = phasePrefix u τ coeff n (E.obs w) := by
      calc
        ∑ i : Fin n, (X i w) * θ i =
            ∑ i : Fin n, θ i * signalPhase u (times i.castSucc) (times i.succ) (E.obs w) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hp : signalPhase u (times i.castSucc) (times i.succ) (E.obs w) =
                  E.projectedNoise u (times i.succ) w - E.projectedNoise u (times i.castSucc) w := by
                simpa using E.signalPhase_projectedNoise u 1 (times i.castSucc) (times i.succ) w
              dsimp [X]
              rw [hp]
              ring
        _ = phasePrefix u τ coeff n (E.obs w) := by
              symm
              exact phasePrefix_fin u n times θ (E.obs w)
    have hstep_prod :
        Complex.ofReal (∏ j ∈ Finset.range n,
          Real.exp (-((τ (j+1) : ℝ) - τ j) * (coeff j)^2 / 2)) =
        ∏ i : Fin n,
          Complex.exp (-((times i.succ : ℝ) - times i.castSucc) * (θ i)^2 / 2) := by
      rw [Complex.ofReal_prod, ← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl
      intro i hi
      have ht₀ : (⟨min i.val n, by omega⟩ : Fin (n+1)) = i.castSucc := by
        apply Fin.ext
        simp
      have ht₁ : (⟨min (i.val+1) n, by omega⟩ : Fin (n+1)) = i.succ := by
        apply Fin.ext
        simp
      dsimp [τ]
      rw [ht₀, ht₁]
      simp [coeff, i.is_lt]
    have hprod :
        ∏ i : Fin n,
          Complex.exp (-((times i.succ : ℝ) - times i.castSucc) * (θ i)^2 / 2) =
        ∏ i, charFun (E.P.map (X i)) (θ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hstep : times i.castSucc ≤ times i.succ := htimes i.castSucc_le_succ
      simpa [X] using
        (E.projectedIncrement_charFun u hu (times i.castSucc) (times i.succ) hstep (θ i)).symm
    calc
      charFun (E.P.map (fun w => toLp 2 (X · w))) θ =
          ∫ w, Complex.exp (phasePrefix u τ coeff n (E.obs w) * Complex.I) ∂E.P := by
            rw [charFun_apply, integral_map hY.aemeasurable (by fun_prop)]
            apply integral_congr_ae
            filter_upwards [] with w
            simp only [PiLp.inner_apply, Real.inner_apply, hinner w]
      _ = Complex.ofReal (∏ j ∈ Finset.range n,
            Real.exp (-((τ (j+1) : ℝ) - τ j) * (coeff j)^2 / 2)) :=
              E.phasePrefix_charIntegral u hu τ coeff hτ n
      _ = ∏ i : Fin n,
            Complex.exp (-((times i.succ : ℝ) - times i.castSucc) * (θ i)^2 / 2) := hstep_prod
      _ = ∏ i, charFun (E.P.map (X i)) (θ i) := hprod
  exact (iIndepFun_iff_charFun_pi hX).2 hchar

theorem projectedNoise_law (E : Experiment d) (u : Load d)
    (hu : uniform (fun a => (u a)^2) = 1) (t : ℝ≥0) :
    HasLaw (E.projectedNoise u t) (gaussianReal 0 t) E.P := by
  refine ⟨(E.projectedNoise_meas u t).aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  funext c
  rw [E.projectedNoise_charFun u hu t c, charFun_gaussianReal]
  simp
  ring_nf

theorem projectedNoise_preBrownian (E : Experiment d) (u : Load d)
    (hu : uniform (fun a => (u a)^2) = 1) :
    IsPreBrownianReal (E.projectedNoise u) E.P :=
  HasIndepIncrements.isPreBrownianReal_of_hasLaw
    (fun t => E.projectedNoise_law u hu t) (E.projectedNoise_hasIndepIncrements u hu)

theorem projectedNoise_brownian (E : Experiment d) (u : Load d)
    (hu : uniform (fun a => (u a)^2) = 1) (hpaths : E.ContinuousPaths) :
    IsBrownianReal (E.projectedNoise u) E.P where
  toIsPreBrownianReal := E.projectedNoise_preBrownian u hu
  cont := E.projectedNoise_continuous_ae u hpaths

end Experiment

end
end Landau.Velocity.Walk
