module
public import Sharp.Coupon28Trace
public import Sharp.Coupon28Pool
public import Sharp.Coupon28Price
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

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk

namespace Turn

variable [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d}
    {k : Fin d} {P p : Space d} {δ : ℝ} {C : ℝ → ℝ}

/-- A comparison with the star mask for arbitrary initial covariance.
Only the adjoint weights are tied on the transverse coordinates. -/
theorem physical (hv : MomentFlow ν) (he : ν 0 = A.start) (ht : 0 < t)
    (hr : Rich A.start) (hk : ∀ i, Velocity.diagonal A.start i ≤ Velocity.diagonal A.start k)
    (hδ : MinDiffusion A.start δ) (hp : ∀ i, 0 < p i) (hl : Level k p)
    (h₀ : 0 ≤ C 0) (hC : ContinuousOn C (Icc 0 t))
    (hD : ∀ s ∈ Ioc 0 t, ∃ r, HasDerivAt C r s ∧ due A.start k p t s ≤ r)
    (hP : C t ≤ allowance A.start t (Axial.timeX t) p P) :
    2*Axial.timeX t*dissipationAt ν t ≤
      price A.start t (Axial.timeX t) p P (chordInfo A.start δ ((d:ℝ)/order d) t) := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have hb := tag_logs_of_deriv hv.dim hs hδ (fun a =>
    tag_branch_derivative hv.dim hs hδ (A.z a)) ht
  obtain ⟨hβ,hβ',hi⟩ := chord_top hv.dim hs hδ
  have ha := costs hv he h₀ hC hD
  have ht' : (track A.start (star k) p t).p t = p := evolve_top p _
  have hI (i : Fin d) : tagInfo A (tagLogKernel A δ t) i ≤
      chordInfo A.start δ ((d:ℝ)/order d) t i :=
    tag_info_bound fun a => chord_tag_info hv.dim hs hδ hβ hβ' hi ht a i
      (tag_prepared hv.dim hs hδ ht a).1 (hb a).2
  have h := (ready hv.dim hs hp hl t).price (P:=P) hv he ht rfl (Axial.timeX_pos ht).le
    (physical_trace hv.dim hs hr hk hp t) ha
    (by rw [ht'];exact hP) (fun a => hr.tail (A.z a) _ ht)
    (fun a => hr.detect (A.z a) _ ht) hb hI
  rw [ht'] at h
  exact h

#print axioms physical

end Turn

end Dual

end
end Landau.Sharp
