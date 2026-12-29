module
public import Sharp.SplitHeat29BandAlong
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
namespace Tray

theorem along_a (p : Tray) (g : ℝ) : Along p (fun _ => g) (fun z => z) := by
  have hJ : Flat p.J := by
    intro θ u v
    unfold J
    unfold mix
    ring
  have he : Flat p.e := by
    intro θ u v
    unfold e
    rw [hJ θ u v]
    unfold mix
    ring
  have hr : Flat p.r := by
    intro θ u v
    unfold r
    rw [he θ u v]
    unfold mix
    ring
  have hl : Flat p.l := by
    intro θ u v
    unfold l
    rw [he θ u v]
    unfold mix
    ring
  have hP : Flat p.P := by
    intro θ u v
    unfold P
    rw [hr θ u v,hJ θ u v]
    unfold mix
    ring
  have hE : Flat p.E := by
    intro θ u v
    unfold E
    rw [hr θ u v,hl θ u v]
    unfold mix
    ring
  have htax : Flat p.tax := by
    intro θ u v
    unfold tax
    rw [hP θ u v]
    unfold mix
    ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intro θ u v <;> dsimp only
  · rw [hr θ u v]
    unfold mix
    ring
  · rw [hr θ u v]
    unfold mix
    ring
  · unfold small
    rw [hl θ u v,hE θ u v,hr θ u v,he θ u v,htax θ u v]
    unfold mix
    ring
  · unfold first
    rw [hl θ u v,hE θ u v]
    unfold mix
    ring
  · rw [hl θ u v]
    unfold mix
    ring
  · unfold second
    rw [hl θ u v,hE θ u v]
    unfold mix
    ring
  · rw [hl θ u v]
    unfold mix
    ring

end Tray

end Band

end SplitHeat
end Dual
end
end Landau.Sharp
