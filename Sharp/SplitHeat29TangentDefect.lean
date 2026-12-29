module
public import Sharp.SplitHeat29TangentStability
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

open Landau.Paper.TwoBeamAudit

/-- Quantitative rigidity on the original physical class. If the deficit
is O(t), the initial mean squared distance to a line is O(t²). -/
theorem defect_of_spin [NeZero d] (hd : 3 ≤ d) (hu : Spin d) :
    ∃ a > (0:ℝ), ∃ ε > (0:ℝ), ∀ f : ℝ → Space d → ℝ, testData f →
      ∃ w : Space d, r2 w = 1 ∧ ∀ t ∈ Ioc 0 a,
        (d:ℝ)+1-Thin.actual f t ≤ ε →
          Thin.transverse (densityMeasure (f 0)) w ≤
            32*order d*t*((d:ℝ)+1-Thin.actual f t-t/4) := by
  obtain ⟨a,ha,ε,hε,hh⟩ := stability_of_spin hd hu
  have hq := order_pos (d:=d) (by omega)
  refine ⟨a,ha,ε,hε,?_⟩
  intro f hf
  obtain ⟨w,hw,hc⟩ := hh f hf
  refine ⟨w,hw,?_⟩
  intro t ht he
  have hp := ht.1
  have hx := hc t ht
  rw [add_comm,← le_sub_iff_add_le,min_le_iff] at hx
  rcases hx with hx|hx
  · linarith only [hx,hp,he]
  field_simp at hx
  linarith only [hx]

#print axioms defect_of_spin

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
