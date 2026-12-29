module
public import Sharp.SplitHeat29FlameValue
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

def request (μ : Measure (Space d)) (k : Fin d) (T δ t : ℝ) (i : Fin d) :=
  Orbit.clock.c t*prescribed μ t i+Orbit.clock.u t*
    (Band.profile T δ).N (Band.scheme μ k T δ) k t i

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem request_eq (μ : Measure (Space d)) (k i : Fin d) :
    request μ k T δ t i =
      p.c + p.slope*(prescribed μ t i-1)+(Band.profile T δ).demand k t i+
        flux k (Dual.axis k (p.rr a) (p.ll a)) p.V i := by
  have hN : (Band.scheme μ k T δ).N t = Velocity.driftRate (prescribed μ t) (order d) := rfl
  rw [request,Profile.N,hN,v.pricing,adjusted,Tangent.drift_point v.two,v.n_eq,v.diff]
  change Orbit.clock.c t*prescribed μ t i+Orbit.clock.u t*
    (4*p.n*(1-prescribed μ t i) +
      ((Band.profile T δ).demand k t i+
        flux k (Dual.axis k (p.rr a) (p.ll a)) p.V i)/Orbit.clock.u t) = _
  rw [v.clock_C,v.clock_X]
  have he : 4*p.X*p.n = 2*p.c*p.n*p.s := by unfold Tray.X Tray.c;ring
  rw [mul_add p.X,mul_div_cancel₀ _ v.x0.ne']
  unfold Tray.slope
  linear_combination (1-prescribed μ t i)*he

theorem hot_request (hk : diffusivity μ k = δ) :
    request μ k T δ t k = p.heat g := by
  rw [v.request_eq,v.low hk]
  simp only [Profile.demand,SplitHeat.two,ite_true,flux,v.speed,v.trans]
  unfold Tray.heat Tray.h
  ring

theorem cold_request (μ : Measure (Space d)) (hi : i ≠ k) :
    request μ k T δ t i =
      p.lead+p.slope*((p.j-p.j*Velocity.diagonal μ i)*p.R g)+p.j*p.η a := by
  rw [v.request_eq,v.pres]
  simp only [Profile.demand,SplitHeat.two,ite_eq_right hi,flux,Dual.axis,ite_true,
    v.j_eq]
  rw [v.transverse,v.trans,v.axial]
  have he : p.c+2*p.y/p.U-4*p.X=p.lead := by
    have := v.good.u0
    have := v.good.U0
    unfold Tray.lead Tray.c Tray.X
    field_simp
    unfold Tray.u Tray.U
    ring
  unfold Tray.diffAt Tray.η Tray.V
  rw [← he]
  ring
end Feed
#print axioms Feed.cold_request

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
