module
public import Sharp.SplitHeat29LineSide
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

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

theorem top_first (hd : 2 ≤ d) :
    Tendsto (fun s => (Line.top d s (Orbit.clock.u s) 0-1)/s)
      (𝓝[>] (0:ℝ)) (𝓝 (1-2*(Axial.n (order d)+1)/3)) := by
  have hn := n_pos hd
  have hx : 0 < 8*Axial.n (order d) := by positivity
  have hh := ((X_second.mul (H_scale hd)).add (hot_gap hd)).div (cap_scale hd) hx.ne'
  rw [show (1*(8*Axial.n (order d)) +
      -16*Axial.n (order d)*(Axial.n (order d)+1)/3)/(8*Axial.n (order d)) =
      1-2*(Axial.n (order d)+1)/3 by field_simp;ring] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (cap_scale hd).eventually (lt_mem_nhds hx)] with s hs hv
  have hs' : 0 < s := hs
  have h₀ := (div_pos_iff_of_pos_right (sq_pos_of_pos hs')).mp hv
  change ((Orbit.clock.u s-s)/s^2 * (H d s/s) +
      (s*H d s-Line.cap d s)/s^3)/(Line.cap d s/s^2) =
    ((Orbit.clock.u s * H d s + 0)/Line.cap d s-1)/s
  field_simp
  ring

theorem low_first (hd : 2 ≤ d) :
    Tendsto (fun s => (Line.low d s (Orbit.clock.u s) 0-1/2)/s)
      (𝓝[>] (0:ℝ)) (𝓝 (1/2-Axial.n (order d))) := by
  have hn := n_pos hd
  have hg := (g' hd 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [g_zero] at hg
  have hh := ((X_second.mul hg).add (cold_gap hd)).div (E_scale hd) (by positivity)
  rw [show (1*(2*Axial.n (order d)) + -4*(Axial.n (order d))^2)/(4*Axial.n (order d)) =
      1/2-Axial.n (order d) by field_simp;ring] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have he : 0 < E d s := Line.gap_pos hd hs'
  change ((Orbit.clock.u s-s)/s^2 * g d s + (s*g d s-E d s/2)/s^2)/(E d s/s) =
      ((Orbit.clock.u s*g d s+0)/E d s-1/2)/s
  field_simp
  ring

#print axioms top_first
#print axioms low_first

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
