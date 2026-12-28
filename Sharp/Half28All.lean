module
public import Sharp.Half28Frame
public import Sharp.Lift28Aligned
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Half

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ}

open Lift Landau.Sharp.Dual Landau.Paper.TwoBeamAudit
variable {ξ : Curve 3} {w : Space 3}

/-- All times in a class described entirely by the original data.
The first and second moments are taken about the same principal line. -/
def Condition (ρ : Measure (Space 3)) : Prop :=
  ∃ w : Space 3, Aligned ρ w ∧ Real.sqrt 3*first ρ w ≤ 2*Thin.transverse ρ w

theorem all_times (hv : Weak ξ) (hn : Normalized (ξ 0))
    (h : Condition (ξ 0)) (ht : 0 < t) : ScaledD ξ t ≤ 4 := by
  obtain ⟨w,hw,hb⟩ := h
  rcases lt_or_ge (Thin.transverse (ξ 0) w) 1 with hl|hl
  · obtain ⟨γ,k,hγ,hk,hδ,hf,he⟩ := Lift.axes hv hn hw hl
    rw [← he t ht]
    rw [hδ,hf] at hb
    exact Half.frame hγ hk (by linarith only [hb]) ht
  exact Prompt.weak hv hn ht (Prompt.region_away fun u hu =>
    le_trans (by linarith only [hl]) (hw.2 u hu))

theorem smooth_all_times {f : ℝ → Space 3 → ℝ}
    (hf : testData f) (ht : 0 < t) (hr : Condition (densityMeasure (f 0))) :
    ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4 := by
  have hs := (same_class Early.h3).mp hf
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
    ((hg.slices t ht.le).canonical_ae rfl).trans (hs.slices t ht.le).ae
  have hb : ScaledD (densityPath g) t ≤ 4 := by
    refine all_times hg.weakEq hu ?_ ht
    rw [h0]
    exact hr
  have hx : ScaledD (densityPath g) t = Thin.actual f t := by
    rw [Thin.actual,Paper.production_eq (hf.1.slices t ht.le),← closedD_congr hae]
    rfl
  rw [hx] at hb
  rw [← Thin.actual_eq Early.h3 hf ht]
  simpa using ENNReal.ofReal_le_ofReal hb

#print axioms all_times
#print axioms smooth_all_times

end Half

end
end Landau.Sharp
