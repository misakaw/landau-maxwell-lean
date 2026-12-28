module
public import Sharp.Early28Original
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

open Landau.Velocity.Walk Landau.Paper.TwoBeamAudit

def SmoothBound (a b C : ℝ) : Prop :=
  ∀ f : ℝ → Space 3 → ℝ, testData f → ∀ t, 0 < t → Region f t a b → Thin.actual f t ≤ C

theorem Window.value (h : Window a b) {f : ℝ → Space 3 → ℝ}
    (hf : testData f) (ht : 0 < t) (hr : Region f t a b) : Thin.actual f t ≤ 4 := by
  have hh := h.original hf ht hr
  rw [← Thin.actual_eq h3 hf ht] at hh
  apply (ENNReal.ofReal_le_ofReal_iff (show (0:ℝ) ≤ 4 by norm_num)).mp
  simpa using hh

theorem Window.sharp (h : Window a b) : IsLeast {C : ℝ | SmoothBound a b C} 4 := by
  refine ⟨fun _ hf _ ht hr => h.value hf ht hr,?_⟩
  intro C hC
  by_contra! hl
  obtain ⟨f,_,t,hf,_,_,ht,hv⟩ := smooth_approach h.time h.width hl
  exact hv.not_ge (hC f hf t ht.1 (Or.inl ht.2.le))

def TubeBound (b C : ℝ) : Prop :=
  ∀ f : ℝ → Space 3 → ℝ, testData f →
    ∀ w : Space 3, r2 w = 1 → Thin.transverse (densityMeasure (f 0)) w ≤ order 3*b →
      ∀ t, 0 < t → Thin.actual f t ≤ C

theorem Window.sharp_near (h : Window a b) : IsLeast {C : ℝ | TubeBound b C} 4 := by
  refine ⟨fun _ hf w hw he _ ht => h.value hf ht (Or.inr ⟨w,hw,he⟩),?_⟩
  intro C hC
  by_contra! hl
  obtain ⟨f,w,t,hf,hw,he,ht,hv⟩ := smooth_approach h.time h.width hl
  exact hv.not_ge (hC f hf w hw he.le t ht.1)

/-- A single family of smooth witnesses can be confined to any
prescribed positive time horizon and any positive transverse width. -/
theorem local_lower (ha : 0 < a) (hb : 0 < b) {C : ℝ}
    (h : ∀ f : ℝ → Space 3 → ℝ, testData f →
      ∀ w : Space 3, r2 w = 1 → Thin.transverse (densityMeasure (f 0)) w < order 3*b →
        ∀ t ∈ Ioo 0 a, Thin.actual f t ≤ C) : 4 ≤ C := by
  by_contra! hl
  obtain ⟨f,w,t,hf,hw,he,ht,hv⟩ := smooth_approach ha hb hl
  exact hv.not_ge (h f hf w hw he t ht)

#print axioms Window.sharp
#print axioms Window.sharp_near
#print axioms local_lower

end Early

end Dual

end
end Landau.Sharp
