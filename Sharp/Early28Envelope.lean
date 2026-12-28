module
public import Sharp.Early28Peak
public import Sharp.Middle28D3ScaleActual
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

def envelope (t : ℝ) := min (1/5) (9/4*scale t)

theorem envelope_cont : Continuous envelope := by
  unfold envelope scale
  fun_prop

theorem envelope_outer : Outer envelope :=
  outer_fifth.min (fun _ hv _ hk _ ht h =>
    FastLateD3ScaleActual.cap_at_scale hv ht hk h.le)

theorem Window.compact (h : Window a b) :
    IsCompact (scores a b envelope) ∧
      IsGreatest (scores a b envelope) (Twin.bestConstant 3) :=
  ⟨compact_scores h.time b envelope_cont,h.maximum envelope_outer envelope_cont⟩

theorem Window.remaining (h : Window a b) :
    Twin.bestConstant 3 = 4 ↔ Test a b envelope :=
  h.test_iff envelope_outer envelope_cont

theorem Window.reduced (h : Window a b) (hx : 4 < Twin.bestConstant 3) :
    ∃ m : ℕ, m ≤ 10 ∧ ∃ (x : Peak.Point m 3) (t : ℝ) (u : Space 3 → ℝ),
      Peak.Valid x ∧ t ∈ Icc a Three.gate ∧
      (∀ i, b ≤ Thin.delta x i) ∧ (∃ k, Thin.delta x k ≤ 1/5 ∧
        Thin.delta x k ≤ 9/4*scale t) ∧
      Peak.Slice x t u ∧ Peak.objective x t u = Twin.bestConstant 3 := by
  obtain ⟨m,hm,x,τ,u,⟨hv,ht,hl,k,hk⟩,hu,ho⟩ :=
    h.attained envelope_outer envelope_cont hx
  exact ⟨m,hm,x,τ,u,hv,ht,hl,⟨k,le_min_iff.mp hk⟩,hu,ho⟩

#print axioms envelope_outer
#print axioms Window.remaining
#print axioms Window.reduced

end Early

end Dual

end
end Landau.Sharp
