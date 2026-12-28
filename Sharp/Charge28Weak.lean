module
public import Sharp.Charge28Lens
public import Sharp.Beam28Frame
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

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

open Landau.Velocity.Walk Landau.Paper.TwoBeamAudit
variable {ξ : Curve 3}

/-- Three directly testable conditions on time or the initial law. -/
def Region (ρ : Measure (Space 3)) (t : ℝ) : Prop :=
  Real.log (16/15) ≤ t ∨
  (∀ w : Space 3, r2 w = 1 → 2*boundary t ≤ Thin.transverse ρ w) ∨
  (∃ w : Space 3, r2 w = 1 ∧ Thin.transverse ρ w ≤ 2*(Axial.timeX t)^3)

theorem Charges.weak (hc : Charges) (hv : Weak ξ) (hn : Normalized (ξ 0))
    (ht : 0 < t) (hr : Region (ξ 0) t) : ScaledD ξ t ≤ 4 := by
  obtain ⟨γ,k,w,hγ,hk,hw,hg,he⟩ := Thin.axes Early.h3 hv hn
  rcases hr with h|h|⟨u,hu,hl⟩
  · rw [← he _ ht]
    exact hc.frame hγ hk ht (Or.inl ((time_cut t).mpr h))
  · rw [← he _ ht]
    have hh := h w hw
    rw [hg,Early.q3] at hh
    exact hc.frame hγ hk ht (Or.inr (Or.inl (by
      change boundary t ≤ diffusivity (γ 0) k
      linarith only [hh])))
  obtain ⟨η,j,hη,hj,hb,ha⟩ := line_frame hv hn hu
  rw [← ha _ ht]
  rw [Early.q3] at hb
  exact hc.frame hη hj ht (Or.inr (Or.inr (by linarith only [hb,hl])))

theorem Charges.smooth (hc : Charges) {f : ℝ → Space 3 → ℝ}
    (hf : testData f) (ht : 0 < t) (hr : Region (densityMeasure (f 0)) t) :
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
    apply hc.weak hg.weakEq hu ht
    rw [h0]
    exact hr
  have hx : ScaledD (densityPath g) t = Thin.actual f t := by
    rw [Thin.actual,Paper.production_eq (hf.1.slices t ht.le),← closedD_congr hae]
    rfl
  rw [hx] at hb
  rw [← Thin.actual_eq Early.h3 hf ht]
  simpa using ENNReal.ofReal_le_ofReal hb

theorem region_away (h : ∀ w : Space 3, r2 w = 1 → 81/2200 ≤ Thin.transverse μ₀ w) :
    Region μ₀ t :=
  Or.inr (Or.inl fun w hw => by linarith only [h w hw,ceiling t])

#print axioms Charges.weak
#print axioms Charges.smooth
#print axioms region_away

end Prompt

end Dual

end
end Landau.Sharp
