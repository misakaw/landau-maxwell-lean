module
public import Sharp.PeakCompactMax28
public import Sharp.SharpStatement28
public import Sharp.Target
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


open Landau.Paper.TwoBeamAudit

theorem physical_time (hd : 2 ≤ d) (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (2*t)-1) *
      (⨆ (f : ℝ → Paper.V d → ℝ) (_ : testData f), Paper.production (f t)) =
        ENNReal.ofReal (scaledSupremum d t) := by
  change _ * atTime d t = ENNReal.ofReal ((Real.exp (2*t)-1)*(JQHL.supremum d t).toReal)
  rw [same_production hd ht, ENNReal.ofReal_mul (exp_pos ht).le,
    ENNReal.ofReal_toReal (fixed_time_bounds (static_estimate hd) hd ht).1]

/-- Equality of the scaled supremum in the original extended-real
formulation and the maximum on the compactified parameter space. -/
theorem physical_maximum (hd : 2 ≤ d) (ht : 0 < t) :
    letI : NeZero d := ⟨by omega⟩
    IsGreatest (ENNReal.ofReal '' scores d t (d*d+d+2))
      (ENNReal.ofReal (Real.exp (2*t)-1) *
        (⨆ (f : ℝ → Paper.V d → ℝ) (_ : testData f), Paper.production (f t))) := by
  let _ : NeZero d := ⟨by omega⟩
  rw [physical_time hd ht]
  have h := maximum hd ht
  refine ⟨⟨_,h.1,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ENNReal.ofReal_le_ofReal (h.2 hv)

/-- The conditions on the initial function are the six conditions in
testData. No atomic or moment cutoff appears on the solution side. -/
theorem physical_iff (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    (∀ (f : ℝ → Paper.V d → ℝ), testData f → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ (d:ℝ≥0∞)+1) ↔
      ∀ (m : ℕ), m ≤ d*d+d+2 → ∀ (x : Point m d), Valid x →
        ∀ t : ℝ, 0 < t → scale t ≤ 13/16 →
          ∀ u, Slice x t u → objective x t u ≤ (d:ℝ)+1 := by
  let _ : NeZero d := ⟨by omega⟩
  exact (real_iff hd).symm.trans (valid_fisher_iff hd)

#print axioms physical_maximum
#print axioms physical_iff

end Peak

end
end Landau.Sharp
