module
public import Sharp.Charge28Peak
public import Sharp.Charge28Weak
public import Sharp.Charge28Finite
public import Sharp.Toll28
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

open Landau.Paper.TwoBeamAudit Landau.Velocity.Walk

theorem charges : Charges := by
  intro ρ hρ k hδ t ht i j hi hj he
  exact charge_bounds hρ ht hδ hi hj he

theorem frame {ξ : Curve 3} (hv : MomentFlow ξ)
    (hk : MinDiffusion (ξ 0) (diffusivity (ξ 0) k)) (ht : 0 < t)
    (hs : Digits.D3.Safe (Axial.timeX t) (diffusivity (ξ 0) k)) :
    ScaledD ξ t ≤ 4 := charges.frame hv hk ht hs

/-- Applies to all normalized weak solutions, including singular initial laws. -/
theorem weak {ξ : Curve 3} (hv : Weak ξ) (hn : Normalized (ξ 0))
    (ht : 0 < t) (hr : Region (ξ 0) t) : ScaledD ξ t ≤ 4 :=
  charges.weak hv hn ht hr

theorem late {ξ : Curve 3} (hv : Weak ξ) (hn : Normalized (ξ 0))
    (ht : Real.log (16/15) ≤ t) : ScaledD ξ t ≤ 4 :=
  weak hv hn ((Real.log_pos (by norm_num : (1:ℝ) < 16/15)).trans_le ht) (Or.inl ht)

theorem smooth {f : ℝ → Space 3 → ℝ} (hf : testData f) (ht : 0 < t)
    (hr : Region (densityMeasure (f 0)) t) :
    ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4 :=
  charges.smooth hf ht hr

theorem smooth_late {f : ℝ → Space 3 → ℝ} (hf : testData f)
    (ht : Real.log (16/15) ≤ t) :
    ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4 :=
  smooth hf ((Real.log_pos (by norm_num : (1:ℝ) < 16/15)).trans_le ht) (Or.inl ht)

theorem smooth_all_times {f : ℝ → Space 3 → ℝ} (hf : testData f)
    (ha : ∀ w : Space 3, r2 w = 1 → 81/2200 ≤ Thin.transverse (densityMeasure (f 0)) w)
    (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4 :=
  smooth hf ht (region_away ha)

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
  exact ⟨a,b,h,compact_scores h.time b,charges.maximum h,charges.original_maximum h,
    charges.test_iff h,charges.original_iff h,charges.finite_iff h⟩

theorem counterexample_iff : ∃ a b, 0 < a ∧ 0 < b ∧
    ∀ E : Experiment 3, 4 < Twin.bestConstant 3 ↔
      ∃ m : ℕ, m ≤ 10 ∧ ∃ (A : Cloud (Fin m) 3) (k : Fin 3) (t : ℝ),
        Standard A.start ∧ MinDiffusion A.start (diffusivity A.start k) ∧
        b < diffusivity A.start k ∧ a < t ∧ inside t (diffusivity A.start k) ∧
        4 < ScaledD (E.pathLaw A.start) t := by
  obtain ⟨a,b,h⟩ := Early.windows
  exact ⟨a,b,h.time,h.width,charges.witness h⟩

#print axioms frame
#print axioms weak
#print axioms late
#print axioms smooth
#print axioms smooth_late
#print axioms smooth_all_times
#print axioms reduction
#print axioms counterexample_iff

end Prompt

end Dual

end
end Landau.Sharp
