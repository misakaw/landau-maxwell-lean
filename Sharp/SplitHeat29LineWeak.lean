module
public import Sharp.SplitHeat29LineFlow
public import Sharp.Beam28Frame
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

variable {w z : ℝ} {C : ℝ → ℝ}

theorem Trial.bound (ha : Trial d G t w z C)
    (hv : MomentFlow ν) (hk : AxialData (ν 0) k) (ht : 0 < t) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  let : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  by_contra! hx
  obtain ⟨ρ,hρ,hfew,hdiag,hu⟩ := atomic_violation E hd hv ht (by positivity) hx
  have : IsProbabilityMeasure ρ := hρ.prob
  obtain ⟨_,_,B,hC⟩ := FewAtoms.cloud hfew hρ.prob
  have hc : AxialData B.start k := by
    rw [AxialData,hC,hdiag]
    exact hk
  obtain ⟨hν,he⟩ := E.velocity_solution hρ hd
  exact hu.not_ge (ha.cloud hν (he.trans hC.symm) hc ht)

theorem Trial.line {y : Space d} (h : Trial d G t w z C)
    (hv : Weak ν) (hn : Normalized (ν 0)) (hy : r2 y = 1)
    (hz : Thin.transverse (ν 0) y = 0) (ht : 0 < t) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  obtain ⟨ξ,k,hm,ha,he⟩ := axial_of_line hv hn hy hz
  rw [← he t ht]
  exact h.bound hm ha ht

#print axioms Trial.bound
#print axioms Trial.line

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
