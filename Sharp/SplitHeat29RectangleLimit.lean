module
public import Sharp.SplitHeat29RectangleShift
public import Sharp.SplitHeat29LineSide
public import Sharp.Early28Slope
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

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

theorem upper_limit (hd : 2 ≤ d) (T : ℝ) :
    ∃ u, Tendsto (fun t => Line.top d t (Orbit.clock.u t) ((shift T).axial t))
      (𝓝[>] (0:ℝ)) (𝓝 u) := by
  have hn := n_pos hd
  have hs := (Chord.scale_ode 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have hw := (Early.scaleSlope.pow 2).mul (hs.const_sub (2*scale T))
  have hh := ((X_first.mul (H_scale hd)).add hw).div (cap_scale hd) (by positivity)
  refine ⟨_,hh.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  change (Orbit.clock.u t/t * (H d t/t) + (scale t/t)^2*(2*scale T-scale t))/
    (Line.cap d t/t^2) =
      (Orbit.clock.u t*H d t + (scale t)^2*(2*scale T-scale t))/Line.cap d t
  rw [div_mul_div_comm,← sq,div_pow,div_mul_eq_mul_div,← add_div,
    div_div_div_cancel_right₀ (by positivity)]

theorem lower_limit (hd : 2 ≤ d) (T : ℝ) :
    ∃ v, Tendsto (fun t => Line.low d t (Orbit.clock.u t) ((shift T).H t))
      (𝓝[>] (0:ℝ)) (𝓝 v) := by
  have hn := n_pos hd
  have hg := (g' hd 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hb := Chord.first_limit (f:=(shift T).H) (by simp [shift,scale]) (shift_diag T 0)
  refine ⟨_,(((X_first.mul hg).add hb).div (E_scale hd) (by positivity)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  change (Orbit.clock.u t/t*g d t+(shift T).H t/t)/(E d t/t) =
    (Orbit.clock.u t*g d t+(shift T).H t)/E d t
  rw [div_mul_eq_mul_div,← add_div,div_div_div_cancel_right₀ ht'.ne']

#print axioms upper_limit
#print axioms lower_limit

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
