module
public import Sharp.SplitHeat29TangentMoving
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

/-- Subadditivity of the quadratic perspective eliminates the
perturbation of the axial temperature, including δ = 0. -/
theorem perspective {e m : ℝ} (he : 0 < e) (hm : 0 < m) (hδ : 0 ≤ δ) (v w : ℝ) :
    (v+δ*w)^2/(2*(e+δ*m)) ≤ v^2/(2*e)+δ*(w^2/(2*m)) := by
  field_simp
  linarith only [mul_nonneg hδ (sq_nonneg (m*v-e*w))]

def hotCost (d : ℕ) (s v : ℝ) :=
  (W d s)^2/(2*thermalFactor d s) + (Orbit.clock.c s)^2*thermalFactor d s/2 +
    2*Orbit.clock.c s*(-2*Yh d s+Yc d s)+4*s*Orbit.clock.c s-
    4*Fh d s-dFh d s+2*Fc d s+8*s*v

theorem hotCost_eq (d : ℕ) (s v : ℝ) :
    hotCost d s v = hotBase d s +
      (W d s-2*thermalFactor d s)^2/(2*thermalFactor d s)+8*s*(v-1/2) := by
  have ht := thermalFactor_pos d s
  unfold hotCost hotBase
  field_simp
  ring

theorem Window.hotCost_lim (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => hotCost d (σ m) (Tangent.right d (τ m) (σ m))/τ m) atTop (𝓝 0) := by
  have ha := h.slope (hot_zero hd) (hotBase_zero' hd)
  have hb := (((h.W_lim hd).pow 2).mul h.toPair.T0).div
    ((h.temp hd).const_mul 2) (by norm_num)
  have hc := (h.ratio.const_mul 8).mul ((h.right hd).sub_const (1/2))
  have hh := (ha.add hb).add hc
  simp only [zero_mul,mul_zero,zero_div,sub_self,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  simp only [Pi.div_apply,hotCost_eq]
  have he := thermalFactor_pos d (σ m)
  have ht := h.toPair.pos m
  field_simp

#print axioms perspective
#print axioms Window.hotCost_lim

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
