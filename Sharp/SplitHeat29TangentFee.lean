module
public import Sharp.SplitHeat29TangentChords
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

def feeRate (d : ℕ) (T δ s : ℝ) :=
  (2*(trialHeat T).diff s*s+δ*s^2)*infoCold d s+
    ((trialHeat T).diff s+δ*s)^2*infoSlope d s

theorem feeScale (d : ℕ) (ht : 0 < T) (hs : 0 < s) (δ : ℝ) :
    feeRate d T δ s/T =
      s*(2*abS T s+δ/T)*(s*infoCold d s) +
      T*(abS T s+δ/T)^2*(s^2*infoSlope d s) := by
  unfold feeRate Profile.diff abS
  field_simp

theorem Window.fee_lim (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => feeRate d (τ m) (ρ m) (σ m)/τ m) atTop (𝓝 0) := by
  have ha := (h.toPair.s0.mul ((h.toPair.ab_lim.const_mul 2).add h.narrow)).mul
    ((info_scale hd).comp h.toPair.small)
  have hb := (h.toPair.T0.mul ((h.toPair.ab_lim.add h.narrow).pow 2)).mul
    ((tilt_scale hd).comp h.toPair.small)
  have hh := ha.add hb
  simp only [zero_mul,add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun m =>
    (feeScale d (h.toPair.pos m) (h.toPair.spos m) (ρ m)).symm)

def turns (d : ℕ) (T δ s : ℝ) :=
  4*beta d*(d:ℝ)^2*coldP d T s*δ*((Orbit.clock.u s)^2/bandClock d 0 s)

theorem Window.turns_lim (h : Window τ σ ρ z y) (hd : 2 ≤ d) :
    Tendsto (fun m => τ m^2*turns d (τ m) (ρ m) (σ m)) atTop (𝓝 0) := by
  have hh := ((((h.toPair.p_lim hd).const_mul (4*beta d*(d:ℝ)^2)).mul
    h.var).mul (h.scatter_lim hd))
  rw [mul_zero,zero_mul] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  simp only [turns,pS,coldP]
  ring

#print axioms Window.fee_lim
#print axioms Window.turns_lim

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
