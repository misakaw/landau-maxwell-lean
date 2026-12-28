module
public import Sharp.ThinLine28
public import Sharp.PeakOriginal28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Thin

open Landau.Dynamics Landau.Velocity.Atom


open Landau.Paper.TwoBeamAudit

variable {f : ℝ → Space d → ℝ}

/-- Use the physical production exactly as defined on the original class. -/
def actual (f : ℝ → Space d → ℝ) (t : ℝ) :=
  (Real.exp (2*t)-1) * (Paper.production (f t)).toReal

theorem finite (hd : 2 ≤ d) (hf : testData f) (ht : 0 < t) :
    Paper.production (f t) ≠ ⊤ := by
  rw [Paper.production_eq (hf.1.slices t ht.le)]
  exact ne_top_of_le_ne_top (fixed_time_bounds (static_estimate hd) hd ht).1
    (le_iSup_of_le f (le_iSup_of_le ((same_class hd).mp hf) le_rfl))

theorem actual_eq (hd : 2 ≤ d) (hf : testData f) (ht : 0 < t) :
    ENNReal.ofReal (actual f t) =
      ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) := by
  rw [actual,ENNReal.ofReal_mul (Peak.exp_pos ht).le,
    ENNReal.ofReal_toReal (finite hd hf ht)]

/-- A single choice of principal direction and coordinate frame works for
all positive times. No extra condition on the covariance is used. -/
theorem realize (hd : 2 ≤ d) (hf : testData f) :
    ∃ (ξ : Curve d) (i : Fin d) (w : Space d), MomentFlow ξ ∧
      MinDiffusion (ξ 0) (diffusivity (ξ 0) i) ∧ r2 w = 1 ∧
      transverse (densityMeasure (f 0)) w = order d * diffusivity (ξ 0) i ∧
      ∀ t, 0 < t → ScaledD ξ t = actual f t := by
  have hs := (same_class hd).mp hf
  have hg := hs.datum
  let g := JQHL.positivePart f
  have hu : Normalized (densityPath g 0) := by
    refine ⟨hg.weakEq.second _ le_rfl,⟨?_⟩,hg.centered,hg.trace⟩
    exact (ENNReal.toReal_eq_one_iff _).mp hg.unit
  have h0 : g 0 = f 0 := funext fun x => max_eq_left (hs.pos x).le
  obtain ⟨ξ,i,w,hξ,hi,hw,he,htime⟩ := axes hd hg.weakEq hu
  refine ⟨ξ,i,w,hξ,hi,hw,?_,?_⟩
  · rw [← h0]
    exact he
  intro t ht
  have hae : canonicalDensity (densityPath g t) =ᵐ[volume] f t :=
    ((hg.slices t ht.le).canonical_ae rfl).trans (hs.slices t ht.le).ae
  rw [htime t ht,actual,Paper.production_eq (hf.1.slices t ht.le),← closedD_congr hae]
  rfl

#print axioms actual_eq
#print axioms realize

end Thin

end
end Landau.Sharp
