module
public import Sharp.SplitHeat29FlamePhysical
public import Sharp.SplitHeat29TangentSum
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
open Landau.Sharp.Dual.SplitHeat.Tangent

namespace Tray
variable (p : Tray)

def localHeat (g a z : ℝ) := (p.lead+p.slope*((p.j-z)*p.R g)+p.j*p.η a)^2/
  (1+(p.j-z)*p.R g)

namespace Good
variable {p : Tray} {g a : ℝ} (hp : p.Good)
include hp

theorem chord (hg : g ∈ Icc (1/10:ℝ) (1/4)) (a : ℝ)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    p.localHeat g a (t*p.D) ≤ Band.mix t (p.localHeat g a 0) (p.localHeat g a p.D) := by
  obtain ⟨_,hM,hN⟩ := hp.denom hg
  have h := Band.mix_sq ht hM hN (p.lead+p.slope*(p.j*p.R g)+p.j*p.η a)
    (p.lead+p.slope*((p.j-p.D)*p.R g)+p.j*p.η a)
  unfold localHeat
  rw [sub_zero]
  have hm : Band.mix t (p.M g) (p.N g) = 1+(p.j-t*p.D)*p.R g := by
    unfold Band.mix M N
    ring
  have hv : Band.mix t (p.lead+p.slope*(p.j*p.R g)+p.j*p.η a)
      (p.lead+p.slope*((p.j-p.D)*p.R g)+p.j*p.η a) =
      p.lead+p.slope*((p.j-t*p.D)*p.R g)+p.j*p.η a := by unfold Band.mix; ring
  rw [hm,hv] at h
  exact h

theorem remainder (hg : g ∈ Icc (1/10:ℝ) (1/4)) (a : ℝ) :
    (p.q-1)*p.localHeat g a 0 + p.localHeat g a p.D =
      p.q*p.lead^2+p.meanCost g a+p.rest g a := by
  obtain ⟨_,hM,hN⟩ := hp.denom hg
  have := hp.hj.1
  unfold localHeat q meanCost rest gap m
  rw [sub_zero,show 1+p.j*p.R g = p.M g from rfl,
    show 1+(p.j-p.D)*p.R g = p.N g from rfl]
  field_simp
  unfold M N
  ring

end Good
end Tray

#print axioms Tray.Good.remainder

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
