module
public import Sharp.Pivot28Path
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
variable {σ l G : ℝ}

/-- Three stages of the transverse entropy derivative. The angular
expectation includes its deterministic contraction factor. -/
structure Paths (t σ l G : ℝ) where
  axial : ℝ → ℝ
  angle : ℝ → ℝ
  restore : ℝ → ℝ
  residual : ℝ
  tangent : ∀ e : ℝ, 0 < e → ∀ᶠ u in 𝓝[>] (0 : ℝ), axial u ≤ e
  hot_cont : ContinuousOn axial (Ioc 0 σ)
  hot : ∀ u ∈ Ioo 0 σ, HotStep t σ l axial u
  angle_zero : angle 0 = 0
  angle_cont : ContinuousOn angle (Icc 0 1)
  turn : ∀ u ∈ Ico 0 1, AngleStep t l angle u
  centered : (2*residual)^2 ≤ 44/25*(σ^2*l/2)
  start : restore 0 = axial σ+residual+angle 1
  restore_cont : ContinuousOn restore (Icc 0 1)
  vary : ∀ u ∈ Ico 0 1, RestoreStep σ l restore u
  finish : restore 1 = G

theorem Paths.control (p : Paths t σ l G) (h : Window t σ l) :
    G ≤ envelope σ (σ*l) l := by
  have hh := hot_path h p.tangent p.hot_cont p.hot
  have hc := cold_velocity h.pos h.low p.centered
  have ha := angle_path h.time h.low p.angle_zero p.angle_cont p.turn
  have hr := restore_path h p.restore_cont p.vary
  rw [p.finish,p.start] at hr
  exact hr.trans ((add_le_add (add_le_add (add_le_add hh hc) ha) le_rfl).trans (combined h))

theorem Paths.actual (p : Paths t (scale t) (δ/scale t) G) (ht : 0 < t)
    (hs : Boost.inside t δ) : G ≤ tilt t δ := by
  have hh := p.control (window ht hs)
  rw [mul_div_cancel₀ _ (scale_pos ht).ne'] at hh
  exact hh

/-- The residual proof obligation for the three-dimensional comparison.
No change to the original family of admissible solutions is made. -/
def Realizes : Prop :=
  ∀ m : ℕ, m ≤ 10 → ∀ (A : Cloud (Fin m) 3) (k : Fin 3) (t : ℝ),
    Standard A.start → MinDiffusion A.start (diffusivity A.start k) →
    0 < t → Boost.inside t (diffusivity A.start k) →
    Nonempty (Paths t (scale t) (diffusivity A.start k/scale t)
      (deriv (Shift.cloudEnergy A k t) 1))

theorem test_of_paths (h : Realizes) : Test := by
  intro m hm A k t hn hδ ht hs
  obtain ⟨p⟩ := h m hm A k t hn hδ ht hs
  exact p.actual ht hs

#print axioms Paths.control
#print axioms test_of_paths

end Prompt.Pivot

end Dual

end
end Landau.Sharp
