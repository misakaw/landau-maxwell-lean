module
public import Sharp.Target
public import SemanticAudit.Verified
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

/-- The independent weak formulation, with only the trace prescribed.
The order of the factors in the coordinate moments follows Article. -/
theorem admissible_iff :
    testData f ↔ Article.Weak f (f 0) ∧ ContDiff ℝ ∞ (f 0) ∧
      (∀ x, 0 < f 0 x) ∧ Article.mass (f 0) = 1 ∧
      (∀ i, (∫ x, x i * f 0 x) = 0) ∧ Article.energy (f 0) = d := by
  rw [Article.weak_iff,Article.energy_eq]
  simp only [testData,Article.mass,mul_comm]

/-- Existence and agreement of both two-particle formulas at every
positive time. There is no condition on the initial Fisher information. -/
theorem classical_value (hd : 2 ≤ d) (hf : testData f) (ht : 0 < t) :
    (∃ h p, Article.Represents h p (f t)) ∧
    ∀ h p, Article.Represents h p (f t) →
      Article.classicalD h p = Paper.production (f t) ∧
      Article.TabaryD h = Paper.production (f t) ∧ Paper.production (f t) ≠ ⊤ := by
  obtain ⟨hw,_,_,hu,_,_⟩ := admissible_iff.mp hf
  have hv := Article.positive_values d hd (f 0) f hw (hu.symm ▸ zero_lt_one) t ht
  refine ⟨hv.1,?_⟩
  intro h p hr
  obtain ⟨he,hfin⟩ := hv.2 h p hr
  have he' := he.trans (Article.Dcl_eq (hw.slices _ ht.le))
  exact ⟨he',hr.2.tabary.trans he',he' ▸ hfin⟩

#print axioms admissible_iff
#print axioms classical_value

end Optimal
end
end Landau.Sharp
