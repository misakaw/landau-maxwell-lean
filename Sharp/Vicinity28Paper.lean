module
public import Sharp.Vicinity28Tube
public import Sharp.ThinSmooth28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk Landau.Paper.TwoBeamAudit

namespace Three

/-- Keep the original density class and the original production, using the
weak theorem only on the physical path associated with that density. -/
theorem smooth_near_line (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (f : ℝ → Space 3 → ℝ), testData f →
      ∀ w : Space 3, r2 w = 1 → Thin.transverse (densityMeasure (f 0)) w ≤ ε →
        ∀ t, a ≤ t → ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ 4 := by
  obtain ⟨ε,hε,hh⟩ := near_line ha
  refine ⟨ε,hε,?_⟩
  intro f hf w hw he t ht
  have hd : 2 ≤ 3 := by decide
  have hp := ha.trans_le ht
  have hs := (same_class hd).mp hf
  have hg := hs.datum
  let g := JQHL.positivePart f
  have hu : Normalized (densityPath g 0) := by
    refine ⟨hg.weakEq.second _ le_rfl,⟨?_⟩,hg.centered,hg.trace⟩
    exact (ENNReal.toReal_eq_one_iff _).mp hg.unit
  have h0 : densityPath g 0 = densityMeasure (f 0) := by
    have h₀ : g 0 = f 0 := funext fun x => max_eq_left (hs.pos x).le
    change densityMeasure (g 0) = _
    rw [h₀]
  have hae : canonicalDensity (densityPath g t) =ᵐ[volume] f t :=
    ((hg.slices t hp.le).canonical_ae rfl).trans (hs.slices t hp.le).ae
  have hb := hh _ hg.weakEq hu w hw (h0 ▸ he) t ht
  have hx : ScaledD (densityPath g) t = Thin.actual f t := by
    rw [Thin.actual,Paper.production_eq (hf.1.slices t hp.le),← closedD_congr hae]
    rfl
  rw [hx] at hb
  rw [← Thin.actual_eq hd hf hp]
  simpa using ENNReal.ofReal_le_ofReal hb

#print axioms smooth_near_line

end Three

end Dual

end
end Landau.Sharp
