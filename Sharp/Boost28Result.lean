module
public import Sharp.Boost28Finite
public import Sharp.Boost28Peak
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

namespace Prompt.Boost
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

open Landau.Paper.TwoBeamAudit Landau.Velocity.Walk

/-- Both the exact maximum on the closed domain and an equivalent
pointwise test on genuine finite laws in the strict interior. -/
theorem reduction : ∃ a b, Early.Window a b ∧
    IsCompact (scores a b) ∧
    IsGreatest (scores a b) (Twin.bestConstant 3) ∧
    IsGreatest (ENNReal.ofReal '' scores a b) (allTimes 3) ∧
    (Twin.bestConstant 3 = 4 ↔ Test a b) ∧
    ((∀ f : ℝ → Space 3 → ℝ, testData f → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4) ↔ Test a b) ∧
    (∀ E : Experiment 3, Twin.bestConstant 3 = 4 ↔ FiniteTest E a b) := by
  obtain ⟨a,b,h⟩ := Early.windows
  exact ⟨a,b,h,compact_scores h.time b,maximum h,original_maximum h,
    test_iff h,original_iff h,finite_iff h⟩

theorem counterexample_iff : ∃ a b, 0 < a ∧ 0 < b ∧
    ∀ E : Experiment 3, 4 < Twin.bestConstant 3 ↔
      ∃ m : ℕ, m ≤ 10 ∧ ∃ (A : Cloud (Fin m) 3) (k : Fin 3) (t : ℝ),
        Standard A.start ∧ MinDiffusion A.start (diffusivity A.start k) ∧
        b < diffusivity A.start k ∧ a < t ∧ inside t (diffusivity A.start k) ∧
        4 < ScaledD (E.pathLaw A.start) t := by
  obtain ⟨a,b,h⟩ := Early.windows
  exact ⟨a,b,h.time,h.width,witness h⟩

#print axioms frame
#print axioms weak
#print axioms late
#print axioms smooth
#print axioms smooth_late
#print axioms smooth_all_times
#print axioms reduction
#print axioms counterexample_iff

end Prompt.Boost

end Dual

end
end Landau.Sharp
