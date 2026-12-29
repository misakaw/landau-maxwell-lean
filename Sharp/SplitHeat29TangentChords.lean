module
public import Sharp.SplitHeat29TangentInfo
public import Sharp.SplitHeat29TangentWindow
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

theorem low_scale (hd : 2 ≤ d) :
    Tendsto (fun s => bandClock d 0 s/s^2) (𝓝[>] (0:ℝ)) (𝓝 (relaxationRate d)) := by
  simp_rw [low_width]
  exact Chord.fisher_slope hd

theorem angular_scale (hd : 2 ≤ d) :
    Tendsto (fun s => Chord.angularWidth d s/s) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  apply Chord.first_limit (Chord.angularWidth_zero _)
  apply (Chord.angular_width_ode hd 0).congr_deriv
  simp [Chord.angularWidth_zero,R_zero]

theorem tilt_scale (hd : 2 ≤ d) :
    Tendsto (fun s => s^2*infoSlope d s) (𝓝[>] (0:ℝ))
      (𝓝 ((2/order d)/(relaxationRate d*(2*((d:ℝ)/order d))))) := by
  have hr := relaxationRate_pos hd
  have hq := order_pos hd
  have ha := ((angular_scale hd).div_const (order d)).div
    ((low_scale hd).mul (Chord.upper_slope hd)) (by positivity)
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ht : 0 < s := hs
  have hl : 0 < bandClock d 0 s := bandClock_pos_of_pos hd le_rfl zero_le_one ht
  have hu : 0 < bandClock d ((d:ℝ)/order d) s := Chord.upper_pos hd ht
  simp only [Pi.div_apply,Chord.upperWidth,infoSlope]
  field_simp

theorem Window.scatter_lim (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => (Orbit.clock.u (σ m))^2/bandClock d 0 (σ m))
      atTop (𝓝 (1/relaxationRate d)) := by
  have hh := ((X_first.comp h.toPair.small).pow 2).div
    ((low_scale hd).comp h.toPair.small) (relaxationRate_pos hd).ne'
  rw [one_pow] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have hs := h.toPair.spos m
  simp only [Pi.div_apply,Function.comp_apply,div_pow]
  rw [div_div_div_cancel_right₀ (sq_pos_of_pos hs).ne']

#print axioms tilt_scale
#print axioms Window.scatter_lim

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
