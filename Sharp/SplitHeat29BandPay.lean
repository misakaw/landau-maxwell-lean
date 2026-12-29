module
public import Sharp.SplitHeat29BandLast
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Band
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreBand
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

def portion (μ : Measure (Space d)) (k : Fin d) (T δ : ℝ) (i : Fin d) :=
  2*Delta.α μ k T (Orbit.clock.u T) 0 0 i -
    weightsAt k T δ i*Delta.floor μ k T (Orbit.clock.u T) ((profile T δ).shift k T i) 0 i

theorem complete_square {V P F : ℝ} (hv : 0 < V) (hp : 0 < P) (h : 1/P=2*F)
    (x b : ℝ) :
    2*(x/V) - P*(((x+F)/V)^2*V+b) = -(P*b+P*(x-F)^2/V) := by
  rw [div_eq_iff hp.ne'] at h
  field_simp
  linarith only [congrArg (fun a => x*a) h]

theorem portion_eq (hd : 2 ≤ d) (hm : Standard μ) (ht : 0 < T) (hδ : 0 ≤ δ)
    (k i : Fin d) :
    portion μ k T δ i =
      -(weightsAt k T δ i*((scale T)^2*Velocity.diagonal μ i)+
        weightsAt k T δ i*(Orbit.clock.u T*clockVarHalf μ T i-(profile T δ).shift k T i)^2/
          clockVar μ T i) := by
  have h := complete_square (clockVar_pos hd hm ht i) (positive_weight ht hδ k i)
    (match_weight ht k i δ) (Orbit.clock.u T*clockVarHalf μ T i)
    ((scale T)^2*Velocity.diagonal μ i)
  have he : (-2*Orbit.clock.u T)^2*meanSq μ T i = (scale T)^2*Velocity.diagonal μ i := by
    have h1 : Real.exp (-2*T)=1-scale T := by rw [scale,sub_sub_cancel]
    have := remaining T
    rw [clk,meanSq,h1]
    field_simp
  simpa only [portion,Delta.floor,Delta.α,Delta.β,zero_mul,add_zero,he] using h

namespace Feed
variable (v : Feed d δ T T p g a)
include v

theorem var_eq (μ : Measure (Space d)) (i : Fin d) :
    clockVar μ T i = p.varAt g (Velocity.diagonal μ i) := by
  rw [clockVar,v.side,v.unit]
  rfl

theorem signal_eq (μ : Measure (Space d)) (i : Fin d) :
    Orbit.clock.u T * clockVarHalf μ T i = p.signal g (Velocity.diagonal μ i) := by
  rw [clockVarHalf,v.clock_X,v.side,v.unit,v.rel,Tray.signal]
  ring

theorem mass_eq (hk : diffusivity μ k = δ) : Velocity.diagonal μ k = p.zh := by
  rw [← v.mass,Tangent.axis_val v.two,hk,order]
  ring

theorem hot_portion (hm : Standard μ) (hk : diffusivity μ k = δ) (hδ : 0 ≤ δ) :
    portion μ k T δ k = -(p.rEnd*(p.y^2*p.zh)+p.gainH g) := by
  rw [portion_eq v.two hm v.time.1 hδ,v.signal_eq,v.var_eq,v.mass_eq hk,v.last]
  simp only [weightsAt,Dual.axis,ite_true,Profile.shift,SplitHeat.two,v.axial,v.last_high]
  rfl

end Feed
#print axioms Feed.hot_portion

end Band

end SplitHeat
end Dual
end
end Landau.Sharp
