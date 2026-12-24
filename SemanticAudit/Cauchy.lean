module

public import SemanticAudit.Benchmark
public import SemanticAudit.Compact
public import SemanticAudit.TimePrimitive

@[expose] public section

/-! The equation integrated from zero in Section 8 and Definition 2.2 are equivalent. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- This comparison starts with the deterministic integrated identity in §8.
It does not appeal to an external existence theorem for a stochastic process. -/
theorem Integrated.weak (h : Integrated f f₀) : Weak f f₀ := by
  refine ⟨h.initial, h.slices, h.jointly, h.locally_bounded, h.continuous,
    fun _ hφ hk _ ht => B_absolute (h.slices _ ht) hφ hk, ?_⟩
  intro φ hφ hk η hη
  have he : pairing (f 0) φ = pairing f₀ φ :=
    integral_congr_ae (h.initial.mul (EventuallyEq.refl _ _))
  apply primitive_tests (F := fun t => pairing (f t) φ) (G := fun t => B φ (f t))
    (h.continuous φ hφ.continuous hk) (fun b hb => (h.balance φ hφ hk b hb).1) _ η hη
  intro t ht
  exact (congrArg (pairing (f t) φ - ·) he).trans (h.balance φ hφ hk t ht).2

theorem same_time_equation : SameTimeEquation := by
  intro d hd f₀ f
  refine ⟨Integrated.weak, fun hw => ?_⟩
  exact ⟨hw.initial, hw.slices, hw.jointly, hw.locally_bounded, hw.continuous,
    fun _ hφ hc _ ht => hw.integrated hd hφ hc ht⟩

theorem Integrated.decay (h : Integrated f f₀) (hd : 2 ≤ d) (hs : 0 ≤ s) (hst : s ≤ t) :
    Dcl (f t) ≤ Dcl (f s) * ENNReal.ofReal (Real.exp (-2 * mass f₀ * (t - s))) :=
  all_masses _ hd _ _ h.weak s t hs hst

end
end Article
