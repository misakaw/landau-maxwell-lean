module
public import Sharp.Peak29FixedApproach
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Peak

open Landau.Velocity.Atom

variable {m d : ℕ}

namespace Fixed
open Landau.Dynamics
variable {t a b c r δ : ℝ} {ν : Curve d} {x : Point m d}

open Landau.Paper.TwoBeamAudit

theorem physical (hd : 2 ≤ d) {f : ℝ → Space d → ℝ} (hf : testData f) (ht : 0 < t) :
    ∃ ξ : Curve d, Weak ξ ∧ Normalized (ξ 0) ∧ ξ 0 = densityMeasure (f 0) ∧
      ScaledD ξ t = Thin.actual f t := by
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
    ((hg.slices t ht.le).canonical_ae rfl).trans (hs.slices t ht.le).ae
  have hx : ScaledD (densityPath g) t = Thin.actual f t := by
    rw [Thin.actual,Paper.production_eq (hf.1.slices t ht.le),← closedD_congr hae]
    rfl
  exact ⟨densityPath g,hg.weakEq,hu,h0,hx⟩

def Tube (d : ℕ) (a b C : ℝ) : Prop :=
  ∀ f : ℝ → Space d → ℝ, testData f → ∀ w : Space d, r2 w = 1 →
    Thin.transverse (densityMeasure (f 0)) w ≤ b → ∀ t ∈ Ioc 0 a, Thin.actual f t ≤ C

theorem local_lower (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 < b)
    (h : Tube d a b r) : (d:ℝ)+1 ≤ r := by
  by_contra! hl
  have hq := order_pos hd
  obtain ⟨f,w,t,hf,hw,hb',ht,hv⟩ := smooth_approach hd ha (div_pos hb hq) hl
  rw [mul_div_cancel₀ _ hq.ne'] at hb'
  exact hv.not_ge (h f hf w hw hb'.le t ⟨ht.1,ht.2.le⟩)

#print axioms physical
#print axioms local_lower

end Fixed
end Peak
end
end Landau.Sharp
