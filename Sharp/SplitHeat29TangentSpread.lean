module
public import Sharp.SplitHeat29TangentCold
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

theorem Window.spread_lim (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => ρ m*spreadCost d (τ m) (σ m)) atTop (𝓝 0) := by
  have hx := X_zero'.continuousAt.tendsto.comp h.toPair.s0
  have hk := (drive_zero' hd).continuousAt.tendsto.comp h.toPair.s0
  have hr := h.temp hd
  have hu := ((hx.const_mul 2).mul_const (beta d)).mul hr
  have hv := ((hr.const_mul (2*beta d)).mul (h.right hd))
  have ha := (((hk.const_mul (-beta d)).add hu).add hv).const_mul (order d)
  have hb := ((h.toPair.s0.const_mul (-2*beta d)).add
    ((h.price_ratio hd).const_mul (4*beta d))).sub hu
  have hh := h.var.mul (((ha.pow 2).add (hb.pow 2)).const_mul 2)
  rw [zero_mul] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply,spreadCost,coldSlope,coldShift,mul_assoc]

def coldExcess (d : ℕ) (T δ s : ℝ) :=
  coldLin d s (right d T s) + δ*spreadCost d T s

theorem Window.coldExcess_lim (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => coldExcess d (τ m) (ρ m) (σ m)) atTop (𝓝 0) := by
  have hh := (h.coldLin_lim hd).add (h.spread_lim hd)
  rw [add_zero] at hh
  exact hh

#print axioms Window.coldExcess_lim

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
