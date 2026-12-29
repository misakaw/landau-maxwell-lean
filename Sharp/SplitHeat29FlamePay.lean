module
public import Sharp.SplitHeat29FlameLast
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

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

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
    Band.portion μ k T δ k = -(p.rEnd*(p.y^2*p.zh)+p.gainH g) := by
  rw [Band.portion_eq v.two hm v.time.1 hδ,v.signal_eq,v.var_eq,v.mass_eq hk,v.last]
  simp only [Band.weightsAt,Dual.axis,ite_true,Profile.shift,SplitHeat.two,v.axial,v.last_high]
  rfl

end Feed
#print axioms Feed.hot_portion

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
