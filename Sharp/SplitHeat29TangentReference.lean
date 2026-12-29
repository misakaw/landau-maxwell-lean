module
public import Sharp.SplitHeat29TangentLimit
public import Sharp.SplitHeat29TangentStart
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

def hotDrive (d : ℕ) (T s : ℝ) :=
  Orbit.clock.c s*E d s+Orbit.clock.u s*
    axialN d s (Orbit.clock.u s) ((trialHeat T).speed s) ((trialHeat T).H s)

def coldDrive (d : ℕ) (T s : ℝ) :=
  Orbit.clock.c s*M d s+Orbit.clock.u s*
    sideN d s (Orbit.clock.u s) (hotP d T s) (coldP d T s)
      ((trialHeat T).axial s) ((trialHeat T).H s) ((trialHeat T).D s)

def forceH (d : ℕ) (T s : ℝ) :=
  Orbit.clock.c s*(coldP d T s-2*hotP d T s)
def forceC (d : ℕ) (T s : ℝ) :=
  Orbit.clock.c s*(beta d*hotP d T s-Axial.n (order d)*coldP d T s)

def axial0 (d : ℕ) (T s : ℝ) :=
  hotP d T s*(hotDrive d T s)^2/(2*E d s)+
    beta d*(Orbit.clock.c s)^2/2*(order d*coldP d T s)*(Line.cap d s+Line.base d s)
def side0 (d : ℕ) (T s : ℝ) :=
  coldP d T s*(coldDrive d T s)^2/(2*M d s)+
    beta d*(Orbit.clock.c s)^2/2*hotP d T s*E d s
def drift0 (d : ℕ) (T s : ℝ) :=
  forceH d T s*(H d s-2*Line.base d s) + order d*(forceC d T s*g d s)
def fee0 (d : ℕ) (T s : ℝ) :=
  2*hotP d T s*(2*(trialHeat T).diff s*Orbit.clock.c s+
    4*((trialHeat T).diff s)^2*infoCold d s)
def charge0 (d : ℕ) (T s : ℝ) :=
  2*((trialHeat T).axial s*forceH d T s+order d*(trialHeat T).H s*forceC d T s)

def baseline (d : ℕ) (T s : ℝ) :=
  gross d s (Orbit.clock.u s) (Orbit.clock.c s) (hotP d T s) (coldP d T s)
    ((trialHeat T).axial s) ((trialHeat T).H s) ((trialHeat T).speed s) ((trialHeat T).D s)

theorem baseline_eq (hd : 2 ≤ d) (hs : 0 < s) (T : ℝ) :
    axial0 d T s+order d*side0 d T s + 2*Orbit.clock.u s*drift0 d T s +
      (fee0 d T s+charge0 d T s) = baseline d T s := by
  unfold axial0 side0 hotDrive coldDrive drift0 forceH forceC fee0 charge0 baseline
  exact axis_scalar _ (order_pos hd) (Line.gap_pos hd hs) (M_pos hd s)
    (top_eq (cap_positive hd hs) _ _) (BeamModel.low_eq hs d hd _ _)
    (U_eq hd hs _ _ _ _) (V_eq hd _ _ _ _ _ _ _ _)

theorem coldDrive_eq (hd : 2 ≤ d) (T s : ℝ) :
    coldDrive d T s = 2*M d s*right d T s :=
  (V_eq hd _ _ _ _ _ _ _ _).symm

theorem p_pos (hd : 2 ≤ d) (hs : s ∈ Ioc 0 T) : 0 < coldP d T s := by
  have ht := lt_of_lt_of_le hs.1 hs.2
  exact L_pos hd (by unfold hotWeight; positivity) (by unfold coldWeight;positivity) hs.2

theorem r_pos (hd : 2 ≤ d) (hs : s ∈ Ioc 0 T) : 0 < hotP d T s := by
  have ht := lt_of_lt_of_le hs.1 hs.2
  let k : Fin d := ⟨0,by omega⟩
  have hh := evolve_pos hd (target_pos ht k) hs.2 k
  rw [target,BeamModel.weights,axis,ite_eq_left rfl] at hh
  exact hh

#print axioms baseline_eq

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
