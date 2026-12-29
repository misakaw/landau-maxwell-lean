module
public import Sharp.SplitHeat29LineRescaling
public import Sharp.SplitHeat29LineInformation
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

variable {τ σ : ℕ → ℝ} {z : ℝ}

theorem relimit {f : ℕ → ℝ} {x y : ℝ}
    (h : Tendsto f atTop (𝓝 x)) (he : x = y) : Tendsto f atTop (𝓝 y) := he ▸ h

theorem Pair.hot_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => hotSum d (τ m) (σ m)) atTop
      (𝓝 (Leading.axial (beta d) z/Axial.n (order d))) := by
  have hn := n_pos hd
  have hf := (((E_scale hd).comp h.small).const_mul 2).mul h.ratio
  have ha := hf.mul ((((h.u_lim hd).sub (h.a_lim hd)).pow 2).add ((h.y_lim hd).pow 2))
  have hb := ((h.ratio.const_mul 8).mul h.ab_lim).mul (h.y_lim hd)
  have hc := ((h.ratio.const_mul 8).mul (h.ab_lim.pow 2)).mul ((info_scale hd).comp h.small)
  have hh := (ha.add hb).add hc
  refine relimit hh ?_
  rw [Leading.axial,n_eq]
  field_simp
  ring

def sideCost (j z : ℝ) :=
  2*((Leading.Y j z-Leading.D j z-Leading.C j z/Leading.p j z)^2+
    (-Leading.n j*z-Leading.D j z)^2)/Leading.n j+16*j*Leading.n j*z^2

theorem dim_relation (hd : 2 ≤ d) : beta d*(order d+1) = Axial.n (order d) := by
  have hq := order_pos hd
  unfold beta Axial.n
  field_simp

theorem Pair.cold_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => coldSum d (τ m) (σ m)) atTop (𝓝 (sideCost (beta d) z)) := by
  have hn := n_pos hd
  have ha := ((h.M_lim hd).const_mul 2).mul (((h.v_lim hd).sub (h.d_lim hd)).pow 2)
  have hf := (h.T0.mul ((h.c_lim.add (h.a_lim hd)).sub (h.d_lim hd))).const_add 1
  have hb := ((((cap_scale hd).comp h.small).const_mul (2*beta d)).mul
    (h.ratio.pow 2)).mul (hf.pow 2)
  have hc := ((h.base_lim d).const_mul (2*beta d)).mul
    (((h.c_lim.sub (h.x_lim.const_mul 2)).sub (h.d_lim hd)).pow 2)
  have hh := (ha.add hb).add hc
  rw [mul_assoc 2 (beta d) (order d+1),dim_relation hd,zero_mul,add_zero] at hh
  refine relimit hh ?_
  rw [sideCost,n_eq]
  have hp := h.p_pos hd
  field_simp
  ring

#print axioms Pair.hot_lim
#print axioms Pair.cold_lim

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
