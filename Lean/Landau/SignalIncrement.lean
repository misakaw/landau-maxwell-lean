module

public import Landau.PathObservation
public import Landau.SignatureLimit

@[expose] public section

/-! Characteristic functions with arbitrary bounded continuous tests of
finitely many observations up to the left endpoint. They identify Gaussian
increments independent of the history of all the driven processes. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


def Known {E : Type} (t : ℝ) (G : Records d → E) : Prop :=
  ∀ v w, (∀ p : Tag d, p.2.1 ≤ t → v p = w p) → G v = G w

theorem Known.past {E : Type} {G : Records d → E} (hg : Known t G) (n : ℕ) :
    Past (tick n t) (fun w => G (record n w)) := by
  intro w v he
  refine hg _ _ (fun p hp => ?_)
  exact congrFun (((p.1.past n p.2.1).mono (tick_mono n hp)) w v he) p.2.2

theorem Known.constant {E : Type} (a : E) (t : ℝ) :
    Known t (fun _ : Records d => a) := fun _ _ _ => rfl

theorem Known.pair {E H : Type} {G : Records d → E} {F : Records d → H} (hg : Known t G)
    (hf : Known t F) : Known t (fun r => (G r,F r)) :=
  fun x y h => Prod.ext (hg x y h) (hf x y h)

theorem Known.comp {E H : Type} {G : Records d → E} (hg : Known t G) (f : E → H) :
    Known t (fun r => f (G r)) := fun x y h => congrArg f (hg x y h)

theorem Model.known (M : Model d) (hst : s ≤ t) : Known t (M.value s) :=
  fun _ _ he => funext fun i => he (M,s,i) hst

variable [NeZero d]

def signalPhase (u : Load d) (s t : ℝ) (r : Records d) :=
  ∑ a, u a * (driver a t r - driver a s r)

theorem phase_cylinder (u : Load d) (s t : ℝ) : Cylinder (signalPhase u s t) := by
  unfold signalPhase
  exact Cylinder.sum _ fun a _ => (Cylinder.const _).mul
    ((driver_cylinder a t).sub (driver_cylinder a s))

theorem phase_read (u : Load d) (s t : ℝ) (n : ℕ) (w : Seed d) :
    signalPhase u s t (record n w) = phase (mesh 1 n) u (tick n s) (tick n t) w := by
  simp only [signalPhase,phase,driver_read]

namespace Experiment
variable (E : Experiment d)

theorem wave {F : ℝ → ℝ} (hf : Harmonic F) (hc : Continuous F)
    (hb : ∀ x, ‖F x‖ ≤ 1) {G : Records d → ℝ} (hg : Cylinder G) (hk : Known s G)
    {C : ℝ} (hC : ∀ r, ‖G r‖ ≤ C) (hs : 0 ≤ s) (hst : s ≤ t) (u : Load d) :
    (∫ w, G (E.obs w) * F (signalPhase u s t (E.obs w)) ∂E.P) =
      (∫ w, G (E.obs w) ∂E.P) * F 0 * Real.exp ((t-s)*(-(uniform fun a => (u a)^2)/2)) := by
  have hu (r : Records d) : ‖G r * F (signalPhase u s t r)‖ ≤ C := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans (hC r)
  have hp := E.convergence (hg.mul ((phase_cylinder u s t).comp hc)) hu
  have hh := ((E.convergence hg hC).mul_const (F 0)).mul (signature_limit u hs hst)
  refine tendsto_nhds_unique hp (hh.congr fun n => ?_)
  simp_rw [phase_read]
  exact (hf.expect (hk.past n) (mesh 1 n) u (tick_mono n hst)).symm

theorem cos_increment {G : Records d → ℝ} (hg : Cylinder G) (hk : Known s G)
    {C : ℝ} (hC : ∀ r, ‖G r‖ ≤ C) (hs : 0 ≤ s) (hst : s ≤ t) (u : Load d) :
    (∫ w, G (E.obs w) * Real.cos (signalPhase u s t (E.obs w)) ∂E.P) =
      (∫ w, G (E.obs w) ∂E.P) * Real.exp ((t-s)*(-(uniform fun a => (u a)^2)/2)) := by
  have he := E.wave harmonic_cos Real.continuous_cos (by simpa using Real.abs_cos_le_one)
    hg hk hC hs hst u
  rwa [Real.cos_zero,mul_one] at he

theorem sin_increment {G : Records d → ℝ} (hg : Cylinder G) (hk : Known s G)
    {C : ℝ} (hC : ∀ r, ‖G r‖ ≤ C) (hs : 0 ≤ s) (hst : s ≤ t) (u : Load d) :
    (∫ w, G (E.obs w) * Real.sin (signalPhase u s t (E.obs w)) ∂E.P) = 0 := by
  have he := E.wave harmonic_sin Real.continuous_sin (by simpa using Real.abs_sin_le_one)
    hg hk hC hs hst u
  rwa [Real.sin_zero,mul_zero,zero_mul] at he

end Experiment

end
end Landau.Velocity.Walk
