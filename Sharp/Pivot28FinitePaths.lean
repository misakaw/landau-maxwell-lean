module
public import Sharp.Pivot28Finite
public import Sharp.Pivot28Assemble
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk
variable {σ l g e : ℝ}

/-- A finite comparison on an interval bounded away from zero. The single
error bound may depend on the initial width and the cloud. -/
structure FinitePaths (t σ l g e : ℝ) where
  left : ℝ
  axial : ℝ → ℝ
  angle : ℝ → ℝ
  restore : ℝ → ℝ
  residual : ℝ
  inside : left ∈ Ioc 0 σ
  start_small : axial left ≤ e
  hot_cont : ContinuousOn axial (Icc left σ)
  hot : ∀ u ∈ Ico left σ, AxialApprox t σ l e axial u
  angle_zero : angle 0 = 0
  angle_cont : ContinuousOn angle (Icc 0 1)
  turn : ∀ u ∈ Ico 0 1, TurnApprox t l e angle u
  centered : (2*residual)^2 ≤ 44/25*(σ^2*l/2)
  start : restore 0 = axial σ+residual+angle 1
  restore_cont : ContinuousOn restore (Icc 0 1)
  vary : ∀ u ∈ Ico 0 1, RestoreApprox σ l restore u
  finish : restore 1 = g

theorem FinitePaths.bound (p : FinitePaths t σ l g e) (he : 0 < e)
    (h : Window t σ l) (hl : l ≤ 1/4) :
    g ≤ envelope σ (σ*l) l + 3*e := by
  have ha := approx_axial h hl he ⟨p.inside.1.le,p.inside.2⟩ p.start_small p.hot_cont p.hot
  have hb := approx_turn h he p.angle_zero p.angle_cont p.turn
  have hc := cold_velocity h.pos h.low p.centered
  have hd := approx_restore h p.restore_cont p.vary
  rw [p.finish,p.start] at hd
  linarith only [ha,hb,hc,hd,combined h,he,mul_le_mul_of_nonneg_right h.top he.le]

theorem estimate_limit {G : ℕ → ℝ} (hg : Tendsto G atTop (𝓝 g))
    (hp : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, Nonempty (FinitePaths t σ l (G n) e))
    (h : Window t σ l) (hl : l ≤ 1/4) :
    g ≤ envelope σ (σ*l) l := by
  by_contra! hbad
  let ε := (g-envelope σ (σ*l) l)/4
  have he : 0 < ε := by unfold ε;linarith
  have ha := le_of_tendsto hg ((hp ε he).mono (fun _ hn => (Classical.choice hn).bound he h hl))
  unfold ε at ha
  linarith

theorem limit_at_time {G : ℕ → ℝ} (hg : Tendsto G atTop (𝓝 g))
    (hp : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      Nonempty (FinitePaths t (scale t) (δ/scale t) (G n) e))
    (ht : 0 < t) (hs : Boost.inside t δ) : g ≤ tilt t δ := by
  have hh := estimate_limit hg hp (window ht hs) (lambda_bound ht hs)
  rw [mul_div_cancel₀ _ (scale_pos ht).ne'] at hh
  exact hh

/-- It suffices to approximate the entropy derivative. No derivative of
a limiting angle parametrization is required. -/
def FiniteTest : Prop :=
  ∀ m : ℕ, m ≤ 10 → ∀ (A : Cloud (Fin m) 3) (k : Fin 3) (t : ℝ),
    Standard A.start → MinDiffusion A.start (diffusivity A.start k) →
    0 < t → Boost.inside t (diffusivity A.start k) →
    ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 (deriv (Shift.cloudEnergy A k t) 1)) ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, Nonempty
        (FinitePaths t (scale t) (diffusivity A.start k/scale t) (G n) e)

theorem test_of_finite (h : FiniteTest) : Test := by
  intro m hm A k t hn hδ ht hs
  obtain ⟨G,hg,hp⟩ := h m hm A k t hn hδ ht hs
  exact limit_at_time hg hp ht hs

#print axioms FinitePaths.bound
#print axioms limit_at_time
#print axioms test_of_finite

end Prompt.Pivot

end Dual

end
end Landau.Sharp
