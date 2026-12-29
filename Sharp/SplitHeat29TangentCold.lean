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

theorem cold_perspective {m h q δ z a b : ℝ}
    (hu : 1/2 ≤ m+h) (hz : 0 ≤ z) (hz' : z ≤ q*δ)
    (v y : ℝ) (he : y-2*v*h = z*a+δ*b) :
    (2*m*v+y)^2/(2*(m+h)) ≤ (2*m*v)^2/(2*m)+2*v*y-2*h*v^2+
      δ^2*(2*((q*a)^2+b^2)) := by
  have hp : 0 < m+h := by linarith
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hz' 2) (sq_nonneg a)
  have hh : (z*a+δ*b)^2 ≤ δ^2*(2*((q*a)^2+b^2)) := by
    linarith only [hs,sq_nonneg (z*a-δ*b)]
  rw [show (2*m*v+y)^2/(2*(m+h)) =
      (2*m*v)^2/(2*m)+2*v*y-2*h*v^2+(y-2*v*h)^2/(2*(m+h)) by
    field_simp;ring,he]
  exact add_le_add le_rfl ((div_le_self (sq_nonneg _) (by linarith)).trans hh)

def coldSlope (d : ℕ) (s : ℝ) :=
  -beta d*drive d s + 2*Orbit.clock.u s*beta d*thermalFactor d s
def coldShift (d : ℕ) (T s : ℝ) :=
  -2*beta d*s+4*beta d*s*(hotP d T s/coldP d T s)-
    2*Orbit.clock.u s*beta d*thermalFactor d s
def spreadCost (d : ℕ) (T s : ℝ) :=
  2*((order d*(coldSlope d s+2*beta d*thermalFactor d s*right d T s))^2+
    (coldShift d T s)^2)

theorem Window.price_ratio (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => σ m*(hotP d (τ m) (σ m)/coldP d (τ m) (σ m))) atTop
      (𝓝 (z*(1/12/Leading.p (beta d) z))) := by
  have hh := h.ratio.mul ((h.toPair.r_lim hd).div (h.toPair.p_lim hd) (h.toPair.p_pos hd).ne')
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  have ht := h.toPair.pos m
  have hp : 0 < coldP d (τ m) (σ m) :=
    L_pos hd (by unfold hotWeight;positivity) (by unfold coldWeight;positivity) (h.sample m).2
  change σ m/τ m*((τ m^3*hotP d (τ m) (σ m))/(τ m^2*coldP d (τ m) (σ m))) = _
  field_simp

#print axioms cold_perspective
#print axioms Window.price_ratio

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
