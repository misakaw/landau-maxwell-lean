module

public import Landau.WalkMove

@[expose] public section

/-!
# Time-inhomogeneous symmetric Euler chains

The deterministic drift is independent of time. The finite collection
of noise vectors is allowed to vary continuously in time, including
vanishing Cartesian components.
-/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {d : ℕ} {δ T C : ℝ} {μ : Measure (Space d)}

structure System (d : ℕ) where
  drift : Space d → Space d
  noise : Channel d → ℝ → Space d → Space d
  drift_smooth : ContDiff ℝ ∞ drift
  noise_smooth : ∀ a t, ContDiff ℝ ∞ (noise a t)
  joint : ∀ a, Continuous (fun z : Phase d => noise a z.1 z.2)

abbrev Event (d : ℕ) := Channel d × Bool

namespace System
variable (S : System d)

def jump (δ t : ℝ) (i : Event d) (x : Space d) :=
  move δ x (S.drift x) (S.noise i.1 t x) i.2

def step (δ : ℝ) (k : ℕ) := S.jump δ (k*δ)
def law (μ : Measure (Space d)) (δ : ℝ) := run (S.step δ) μ
def average (δ t : ℝ) (f : Space d → ℝ) (x : Space d) :=
  uniform (fun i => f (S.jump δ t i x))

structure Growth (C T : ℝ) : Prop where
  nonneg : 0 ≤ C
  drift_bound : ∀ x, r2 (S.drift x) ≤ C * weight x
  noise_bound : ∀ a, ∀ t ∈ Icc 0 T, ∀ x, r2 (S.noise a t x) ≤ C * weight x

@[fun_prop] theorem jump_cont (δ t : ℝ) (i : Event d) : Continuous (S.jump δ t i) := by
  have hb := S.drift_smooth.continuous
  have hn := (S.noise_smooth i.1 t).continuous
  unfold jump move
  split <;> fun_prop

theorem step_meas (δ : ℝ) (k : ℕ) (i : Event d) : Measurable (S.step δ k i) :=
  (S.jump_cont _ _ _).measurable

theorem law_zero (δ : ℝ) : S.law μ δ 0 = μ := rfl

theorem law_succ (μ : Measure (Space d)) (δ : ℝ) (k : ℕ) :
    S.law μ δ (k+1) = push (S.step δ k) (S.law μ δ k) := rfl

theorem law_prob [NeZero d] [IsProbabilityMeasure μ] (δ : ℝ) (k : ℕ) :
    IsProbabilityMeasure (S.law μ δ k) := run_prob (S.step_meas _) _

theorem average_integrable [IsFiniteMeasure μ] {f : Space d → ℝ}
    (hf : Continuous f) {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K) (δ t : ℝ) :
    Integrable (S.average δ t f) μ := by
  apply integrable_uniform (f := fun i x => f (S.jump δ t i x))
  exact fun i => (integrable_const K).mono'
    (hf.comp (S.jump_cont δ t i)).aestronglyMeasurable (ae_of_all _ fun x => hb _)

theorem test_step [NeZero d] [IsProbabilityMeasure μ] {f : Space d → ℝ} (hf : Continuous f)
    {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K) (δ : ℝ) (k : ℕ) :
    pairing (S.law μ δ (k+1)) f =
      pairing (S.law μ δ k) (S.average δ (k*δ) f) := by
  let _ := S.law_prob (μ := μ) δ k
  exact integral_push (μ := S.law μ δ k) (S.step_meas δ k) hf.measurable (fun i =>
    (integrable_const K).mono' (hf.comp (S.jump_cont δ (k*δ) i)).aestronglyMeasurable
      (ae_of_all _ fun x => hb _))

variable {S}

theorem Growth.step_weight [NeZero d] (h : S.Growth C T) (hδ : 0 ≤ δ) (hs : δ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space d) :
    S.average δ t weight x ≤ (1+(1+3*C)*δ)*weight x := by
  rw [average,uniform_pair]
  exact uniform_le (fun i => move_weight x _ _ hδ hs (h.drift_bound x) (h.noise_bound i t ht x))

theorem Growth.moment [NeZero d] (h : S.Growth C T) (hδ : 0 ≤ δ) (hs : δ ≤ 1)
    {k : ℕ} (hk : k*δ ≤ T) (hi : Integrable weight μ) :
    Integrable weight (S.law μ δ k) ∧
    (∫ x, weight x ∂S.law μ δ k) ≤ Real.exp ((1+3*C)*T) * ∫ x, weight x ∂μ := by
  have hc := h.nonneg
  refine grow (by positivity : 0 ≤ 1+3*C) hδ hk (S.step_meas δ) weight_cont.measurable
    (fun x => (weight_pos x).le) ?_ hi
  intro j hj x
  have ht : (j:ℝ)*δ ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hδ).trans hk
  exact h.step_weight hδ hs ⟨by positivity,ht⟩ x

end System

theorem integrable_weight [IsFiniteMeasure μ] (h : SecondMoments μ) : Integrable weight μ :=
  (integrable_const _).add h.total.integrable

theorem moments_of_weight (h : Integrable weight μ) : SecondMoments μ := by
  constructor
  intro i
  apply (memLp_two_iff_integrable_sq (continuous_apply i).aestronglyMeasurable).mpr
  refine h.mono' ((continuous_apply i).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖(x i)^2‖ ≤ weight x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (coord_sq x i).trans (le_add_of_nonneg_left zero_le_one)

end
end Landau.Velocity.Walk
