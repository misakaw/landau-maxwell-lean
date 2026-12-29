module
public import Sharp.SplitHeat29FlameExpense
public import Sharp.SplitHeat29TangentRequest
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
variable (v : Feed d δ T t p g a)
include v

theorem clock_X : Orbit.clock.u t = p.X := v.clock_u
theorem clock_C : Orbit.clock.c t = p.c := v.clock_c

theorem pricing (μ : Measure (Space d)) (k : Fin d) :
    (Band.scheme μ k T δ).p t = Dual.axis k (p.rr a) (p.ll a) := by
  change evolve (Dual.axis k (Band.high T δ) (wc T)) T t = _
  rw [BeamModel.weights,v.prices.1,v.prices.2]
  rfl

theorem n_eq : Axial.n (order d) = p.n := by
  unfold Axial.n
  rw [v.q,one_div_one_div]
  rfl

theorem forcing (μ : Measure (Space d)) (k : Fin d) :
    (Band.scheme μ k T δ).q t = Dual.axis k (p.hotQ a) (p.coldQ a) := by
  rw [Scheme.q,v.pricing]
  change force (star k) _ (Orbit.clock.c t) = _
  rw [source_pair v.two,show 1/order d = p.j from v.rank,v.clock_C]
  rfl

end Feed

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
