module
public import Sharp.Early28Sharp
public import Sharp.Early28Envelope
public import Sharp.Early28Complete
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

open Landau.Paper.TwoBeamAudit Landau.Velocity.Walk

theorem smooth_short :
    ∃ a > 0, ∀ f : ℝ → Space 3 → ℝ, testData f → ∀ t ∈ Ioc 0 a,
      ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4 := by
  obtain ⟨a,b,h⟩ := windows
  exact ⟨a,h.time,fun _ hf _ ht => h.original hf ht.1 (Or.inl ht.2)⟩

theorem smooth_tube :
    ∃ ε > 0, ∀ f : ℝ → Space 3 → ℝ, testData f →
      ∀ w : Space 3, r2 w = 1 → Thin.transverse (densityMeasure (f 0)) w ≤ ε →
        ∀ t, 0 < t → ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4 := by
  obtain ⟨a,b,h⟩ := windows
  exact ⟨order 3*b,mul_pos (order_pos h3) h.width,
    fun _ hf w hw he _ ht => h.original hf ht (Or.inr ⟨w,hw,he⟩)⟩

def ShortBound (a C : ℝ) : Prop :=
  ∀ f : ℝ → Space 3 → ℝ, testData f → ∀ t ∈ Ioc 0 a, Thin.actual f t ≤ C

theorem Window.sharp_short (h : Window a b) : IsLeast {C : ℝ | ShortBound a C} 4 := by
  refine ⟨fun _ hf _ ht => h.value hf ht.1 (Or.inl ht.2),?_⟩
  intro C hc
  exact local_lower h.time h.width fun f hf _ _ _ t ht => hc f hf t ⟨ht.1,ht.2.le⟩

theorem sharp_short : ∃ a > 0, IsLeast {C : ℝ | ShortBound a C} 4 := by
  obtain ⟨a,b,h⟩ := windows
  exact ⟨a,h.time,h.sharp_short⟩

theorem sharp_tube : ∃ b > 0, IsLeast {C : ℝ | TubeBound b C} 4 := by
  obtain ⟨a,b,h⟩ := windows
  exact ⟨b,h.width,h.sharp_near⟩

/-- One compact domain suffices for the original supremum, the
pointwise assertion on smooth data, and the real optimal constant. -/
theorem reduction : ∃ a b, Window a b ∧
    IsCompact (scores a b envelope) ∧
    IsGreatest (scores a b envelope) (Twin.bestConstant 3) ∧
    IsGreatest (ENNReal.ofReal '' scores a b envelope) (allTimes 3) ∧
    (Twin.bestConstant 3 = 4 ↔ Test a b envelope) ∧
    ((∀ f : ℝ → Space 3 → ℝ, testData f → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4) ↔ Test a b envelope) ∧
    (∀ E : Experiment 3, Twin.bestConstant 3 = 4 ↔ FiniteTest E a b) := by
  obtain ⟨a,b,h⟩ := windows
  exact ⟨a,b,h,h.compact.1,h.compact.2,h.original_maximum envelope_outer envelope_cont,
    h.remaining,h.original_iff envelope_outer envelope_cont,h.equivalence⟩

#print axioms smooth_short
#print axioms smooth_tube
#print axioms sharp_short
#print axioms sharp_tube
#print axioms reduction

end Early

end Dual

end
end Landau.Sharp
