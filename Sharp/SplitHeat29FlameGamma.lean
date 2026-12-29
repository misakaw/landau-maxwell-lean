module
public import Sharp.SplitHeat29FlameAlong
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
namespace Tray

theorem along_g (p : Tray) (a : ℝ) : Along p (fun z => z) (fun _ => a) := by
  have hK : Flat p.K := by
    intro θ u v
    unfold K
    unfold Band.mix
    ring
  have hZ : Flat p.Z := by
    intro θ u v
    unfold Z
    rw [hK θ u v]
    unfold Band.mix
    ring
  have hR : Flat p.R := by
    intro θ u v
    unfold R
    rw [hZ θ u v]
    unfold Band.mix
    ring
  have hm : Flat p.m := by
    intro θ u v
    unfold m
    rw [hR θ u v]
    unfold Band.mix
    ring
  have hh : Flat p.h := by
    intro θ u v
    unfold h
    rw [hm θ u v]
    unfold Band.mix
    ring
  have hH : Flat p.H := by
    intro θ u v
    unfold H
    rw [hm θ u v]
    unfold Band.mix
    ring
  have hM : Flat p.M := by
    intro θ u v
    unfold M
    rw [hR θ u v]
    unfold Band.mix
    ring
  have hN : Flat p.N := by
    intro θ u v
    unfold N
    rw [hR θ u v]
    unfold Band.mix
    ring
  have hhr : Flat p.hr := by
    intro θ u v
    unfold hr
    rw [hZ θ u v,hm θ u v,hh θ u v]
    unfold Band.mix
    ring
  have hcr : Flat p.cr := by
    intro θ u v
    unfold cr
    rw [hZ θ u v]
    unfold Band.mix
    ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intro θ u v <;> dsimp only
  · rw [hH θ u v]
    unfold Band.mix
    ring
  · rw [hh θ u v]
    unfold Band.mix
    ring
  · unfold small
    rw [hm θ u v,hhr θ u v,hcr θ u v]
    unfold Band.mix
    ring
  · unfold first
    rw [hR θ u v]
    unfold Band.mix
    ring
  · rw [hM θ u v]
    unfold Band.mix
    ring
  · unfold second
    rw [hR θ u v]
    unfold Band.mix
    ring
  · rw [hN θ u v]
    unfold Band.mix
    ring

end Tray

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
