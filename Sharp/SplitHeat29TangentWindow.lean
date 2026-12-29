module
public import Sharp.SplitHeat29TangentFirst
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

variable {τ σ ρ : ℕ → ℝ} {z y : ℝ}

structure Window (τ σ ρ : ℕ → ℝ) (z y : ℝ) : Prop extends Pair τ σ z where
  narrow : Tendsto (fun m => ρ m/τ m) atTop (𝓝 y)

def top (d : ℕ) (T s : ℝ) :=
  Line.top d s (Orbit.clock.u s) ((trialHeat T).axial s)
def low (d : ℕ) (T s : ℝ) :=
  Line.low d s (Orbit.clock.u s) ((trialHeat T).H s)
def left (d : ℕ) (T s : ℝ) :=
  U d s (Orbit.clock.u s) (Orbit.clock.c s) ((trialHeat T).speed s) ((trialHeat T).H s)
def right (d : ℕ) (T s : ℝ) :=
  V d s (Orbit.clock.u s) (Orbit.clock.c s) (hotP d T s) (coldP d T s)
    ((trialHeat T).axial s) ((trialHeat T).H s) ((trialHeat T).D s)

theorem unscale (ht : Tendsto τ atTop (𝓝 0)) (hp : ∀ m, 0 < τ m)
    {f : ℕ → ℝ} {v x : ℝ} (hh : Tendsto (fun m => (f m-v)/τ m) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 v) := by
  have he := (hh.mul ht).add_const v
  rw [mul_zero,zero_add] at he
  exact he.congr' (Eventually.of_forall fun m => by
    rw [div_mul_cancel₀ _ (hp m).ne',sub_add_cancel])

theorem Window.var (h : Window τ σ ρ z y) : Tendsto ρ atTop (𝓝 0) := by
  have hh := h.narrow.mul h.toPair.T0
  rw [mul_zero] at hh
  exact hh.congr' (Eventually.of_forall fun m => div_mul_cancel₀ _ (h.toPair.pos m).ne')

theorem Window.tilt (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => top d (τ m) (σ m)) atTop (𝓝 1) :=
  unscale h.toPair.T0 h.toPair.pos (h.toPair.a_lim hd)

theorem Window.base (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => low d (τ m) (σ m)) atTop (𝓝 (1/2)) :=
  unscale h.toPair.T0 h.toPair.pos (h.toPair.d_lim hd)

theorem Window.left (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => left d (τ m) (σ m)) atTop (𝓝 1) :=
  unscale h.toPair.T0 h.toPair.pos (h.toPair.u_lim hd)

theorem Window.right (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => right d (τ m) (σ m)) atTop (𝓝 (1/2)) :=
  unscale h.toPair.T0 h.toPair.pos (h.toPair.v_lim hd)

#print axioms Window.right

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
