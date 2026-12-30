module
public import Sharp.Optimal30Least
public import Sharp.Supremum
public import Sharp.FixedBounds
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Optimal
variable {d : ℕ}

open Landau.Velocity.Walk Landau.Dynamics Landau.Paper Landau.Paper.TwoBeamAudit
variable {ν : Curve d} {t C : ℝ} {f : ℝ → V d → ℝ}

/-- Exactly the six original conditions, with the admissible interval
explicit. There is no constraint on fourth moments or covariance. -/
def upperConstants (d : ℕ) (T : ℝ) : Set ℝ := {C |
  ∀ f : ℝ → V d → ℝ,
    Paper.Solution f (f 0) →
    ContDiff ℝ ∞ (f 0) →
    (∀ v, 0 < f 0 v) →
    (∫ v, f 0 v) = 1 →
    (∀ i, (∫ v, f 0 v * v i) = 0) →
    (∫ v, f 0 v * Paper.radiusSq v) = d →
    ∀ t ∈ Ioo 0 T, (Real.exp (2*t)-1)*(Paper.production (f t)).toReal ≤ C}

/-- A universal upper bound and sharpness at the initial endpoint
identify the least constant on every open initial interval. -/
theorem interval_of_cap (hd : 2 ≤ d) (hc : Cap d) {T : ℝ} (hT : 0 < T) :
    IsLeast (upperConstants d T) ((d:ℝ)+1) := by
  constructor
  · intro f hw hs hp hu hm he t ht
    exact real_bound hc ⟨hw,hs,hp,hu,hm,he⟩ ht.1
  intro C hC
  refine necessary hd hT ?_
  rintro f ⟨hw,hs,hp,hu,hm,he⟩
  exact hC f hw hs hp hu hm he

/-- Equivalent real formulation for the normalized weak solutions. -/
theorem weak_of_sharp (hd : 2 ≤ d) (he : Twin.bestConstant d = (d:ℝ)+1) :
    IsLeast {C : ℝ | ∀ ν : Curve d, Weak ν → Normalized (ν 0) →
      ∀ t, 0 < t → ScaledD ν t ≤ C} ((d:ℝ)+1) := by
  constructor
  · exact fun _ hw hn _ ht => unframe_bound ((supremum_iff hd).mp he.le) hw hn ht
  intro C hC
  rw [← he]
  refine (supremum_iff hd).mpr ?_
  exact fun ν hv => hC ν hv.toWeak (hv.normal 0 le_rfl).normalized

#print axioms interval_of_cap
#print axioms weak_of_sharp

end Optimal
end
end Landau.Sharp
