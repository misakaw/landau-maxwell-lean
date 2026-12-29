module
public import Sharp.SplitHeat29LineTimes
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

def aS (d : ℕ) (T s : ℝ) :=
  (Line.top d s (Orbit.clock.u s) ((trialHeat T).axial s)-1)/T

def dS (d : ℕ) (T s : ℝ) :=
  (Line.low d s (Orbit.clock.u s) ((trialHeat T).H s)-1/2)/T

theorem Pair.a_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => aS d (τ m) (σ m)) atTop
      (𝓝 (Leading.A (beta d) z/Axial.n (order d))) := by
  have hn := n_pos hd
  have hC := (cap_scale hd).comp h.small
  have hc : 0 < 8*Axial.n (order d) := by positivity
  have hh := (((top_first hd).comp h.small).mul h.ratio).add
    (((h.ratio.const_mul 5).const_sub 11).div hC hc.ne')
  rw [show (1-2*(Axial.n (order d)+1)/3)*z+(11-5*z)/(8*Axial.n (order d)) =
      Leading.A (beta d) z/Axial.n (order d) by
    rw [Leading.A,n_eq];field_simp] at hh
  refine hh.congr' ?_
  filter_upwards [hC.eventually (lt_mem_nhds hc)] with m hm
  have hs := h.spos m
  have ht := h.pos m
  have hv := (div_pos_iff_of_pos_right (sq_pos_of_pos hs)).mp hm
  change (((Orbit.clock.u (σ m)*H d (σ m)+0)/Line.cap d (σ m)-1)/σ m)*(σ m/τ m)+
    (11-5*(σ m/τ m))/(Line.cap d (σ m)/(σ m)^2) =
      ((Orbit.clock.u (σ m)*H d (σ m)+(σ m)^2*(11*τ m-5*σ m))/Line.cap d (σ m)-1)/τ m
  field_simp
  ring

theorem Pair.d_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => dS d (τ m) (σ m)) atTop
      (𝓝 (Leading.D (beta d) z/Axial.n (order d))) := by
  have hn := n_pos hd
  have hh := (((low_first hd).comp h.small).mul h.ratio).add
    (((h.ratio.const_mul 2).const_sub 4).div ((E_scale hd).comp h.small) (by positivity))
  rw [show (1/2-Axial.n (order d))*z+(4-2*z)/(4*Axial.n (order d)) =
      Leading.D (beta d) z/Axial.n (order d) by
    rw [Leading.D,n_eq];field_simp;ring] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have hs := h.spos m
  have ht := h.pos m
  have he : 0 < E d (σ m) := Line.gap_pos hd hs
  change (((Orbit.clock.u (σ m)*g d (σ m)+0)/E d (σ m)-1/2)/σ m)*(σ m/τ m)+
    (4-2*(σ m/τ m))/(E d (σ m)/σ m) =
      ((Orbit.clock.u (σ m)*g d (σ m)+σ m*(4*τ m-2*σ m))/E d (σ m)-1/2)/τ m
  field_simp
  ring

#print axioms Pair.a_lim
#print axioms Pair.d_lim

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
