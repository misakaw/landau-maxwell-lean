module
public import Sharp.SplitHeat29LineHotSlope
public import Sharp.SplitHeat29LineColdSlope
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

def hotSum (d : ℕ) (T s : ℝ) :=
  2*(E d s/s)*(s/T)*((uS d T s-aS d T s)^2+(yS d T s)^2)+
    8*(s/T)*abS T s*yS d T s+8*(s/T)*(abS T s)^2*(s*infoCold d s)

def coldSum (d : ℕ) (T s : ℝ) :=
  2*M d s*(vS d T s-dS d T s)^2+
    2*beta d*(Line.cap d s/s^2)*(s/T)^2*(1+T*(cS T s+aS d T s-dS d T s))^2+
    2*beta d*Line.base d s*(cS T s-2*xS T s-dS d T s)^2

theorem hot_rescale (d : ℕ) (ht : 0 < T) (hs : 0 < s) :
    T^3*hotSum d T s =
      hot (E d s) (Orbit.clock.c s) (Line.top d s (Orbit.clock.u s) ((trialHeat T).axial s))
        (Line.low d s (Orbit.clock.u s) ((trialHeat T).H s))
        (U d s (Orbit.clock.u s) (Orbit.clock.c s) ((trialHeat T).speed s) ((trialHeat T).H s))
        ((trialHeat T).axial s) ((trialHeat T).H s) (infoCold d s) := by
  unfold hotSum yS cS uS aS dS abS hot
  field_simp
  ring

theorem cold_rescale (d : ℕ) (ht : 0 < T) (hs : 0 < s) :
    T^2*coldSum d T s =
      cold (1/order d) (Line.cap d s) (Line.base d s) (M d s) (Orbit.clock.c s)
        (Orbit.clock.u s) (Line.top d s (Orbit.clock.u s) ((trialHeat T).axial s))
        (Line.low d s (Orbit.clock.u s) ((trialHeat T).H s))
        (V d s (Orbit.clock.u s) (Orbit.clock.c s)
          (R d (hotWeight T) (coldWeight T) T s) (L d (hotWeight T) (coldWeight T) T s)
          ((trialHeat T).axial s) ((trialHeat T).H s) ((trialHeat T).D s)) := by
  unfold coldSum vS cS xS aS dS beta cold
  field_simp
  ring

theorem rescale (d : ℕ) (ht : 0 < T) (hs : 0 < s) :
    objective d T s = factor d *
      (rS d T s*hotSum d T s + order d*pS d T s*coldSum d T s) := by
  unfold objective expense net rS pS
  rw [← hot_rescale d ht hs,← cold_rescale d ht hs]
  ring

#print axioms rescale

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
