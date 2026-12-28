module
public import Sharp.Early28Spin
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {ρ : ℕ → Measure (Space 3)} {τ σ : ℕ → ℝ}

structure Slopes (ρ : ℕ → Measure (Space 3)) (k : Fin 3) (τ σ : ℕ → ℝ)
    (a : ℝ) : Prop where
  hA : Tendsto (fun n => (amp (ρ n) k (σ n) k-1)/τ n) atTop (𝓝 (-13/6*a))
  cA : ∀ i, i ≠ k → Tendsto (fun n => (amp (ρ n) k (σ n) i-1/2)/τ n)
    atTop (𝓝 (-7/4*a))

def Refined (ρ : ℕ → Measure (Space 3)) (k : Fin 3) (τ : ℕ → ℝ) : Prop :=
  ∀ σ a, Slice τ σ a → Slopes ρ k τ σ a

theorem Slice.coldSign (u : Slice τ σ a) (h : Tendsto τ atTop (𝓝[>] 0))
    (hi : i ≠ k) :
    Tendsto (fun n => (signed k (σ n) i-1/2)/τ n) atTop (𝓝 (-2*a)) := by
  refine ((u.x h).const_mul (-2)).congr' ?_
  filter_upwards with n
  simp [signed,β,Ray.side,hi]
  ring

theorem Slice.hotSign (u : Slice τ σ a) (h : Tendsto τ atTop (𝓝[>] 0)) (k : Fin 3) :
    Tendsto (fun n => signed k (σ n) k/τ n) atTop (𝓝 (-2*a)) := by
  refine ((u.x h).const_mul (-2)).congr' ?_
  filter_upwards with n
  simp [signed,β,Ray.side]
  ring

theorem deflect {A : ℕ → ℝ} {b c : ℝ} (h : Tendsto τ atTop (𝓝[>] 0))
    (hA : Tendsto (fun n => (A n-c)/τ n) atTop (𝓝 b)) :
    Tendsto A atTop (𝓝 c) := by
  have hh := (Small.temp_zero (f:=fun n => A n-c) h hA).add_const c
  simpa only [zero_add,sub_add_cancel] using hh

theorem hot_burn (h : Narrow ρ k τ) (u : Slice τ σ a) (v : Slopes ρ k τ σ a) :
    Tendsto (fun n => burn (ρ n) k (σ n) k / (τ n)^3) atTop (𝓝 (a^3/12)) := by
  have hh := ((h.hotM u).const_mul 2).mul (((h.hotTarget u).sub v.hA).pow 2)
  rw [show 2*(6*a)*(-9/4*a- -13/6*a)^2 = a^3/12 by ring] at hh
  refine hh.congr' ?_
  filter_upwards with n
  unfold burn
  ring

theorem cold_burn (h : Narrow ρ k τ) (u : Slice τ σ a) (v : Slopes ρ k τ σ a)
    (hi : i ≠ k) :
    Tendsto (fun n => burn (ρ n) k (σ n) i / (τ n)^2) atTop (𝓝 (3/16*a^2)) := by
  have hh := ((h.coldM u hi).const_mul 2).mul (((h.coldTarget u hi).sub (v.cA i hi)).pow 2)
  rw [show 2*(3/2)*(-3/2*a- -7/4*a)^2 = 3/16*a^2 by ring] at hh
  refine hh.congr' ?_
  filter_upwards with n
  unfold burn
  ring

#print axioms hot_burn
#print axioms cold_burn

end Early

end Dual

end
end Landau.Sharp
