module
public import Sharp.Weight28Clock
public import Sharp.Weight28Cost
public import Sharp.Weight28Opt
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

/-- The two analytic properties used by the polynomial comparison are
kept independent of the mask, covariance and terminal weights. -/
structure Rich (μ : Measure (Space d)) [NeZero d] : Prop where
  law : ∀ z, Law (prescribed μ) (tagLaw μ z 1)
  tail : ∀ z, ∀ t, 0 < t → Tails (tagLaw μ z 1 t)
  detect : ∀ z, ∀ t, 0 < t → Detect (tagLaw μ z 1 t)

def Charges (μ : Measure (Space d)) (L : Fin d → Space d) (T : ℝ) (P : Space d) : Prop :=
  ∀ p : Space d, (∀ i, 0 < p i) → ∃ C : ℝ → ℝ, 0 ≤ C 0 ∧ ContinuousOn C (Icc 0 T) ∧
    (∀ s ∈ Ioc 0 T, ∃ r, HasDerivAt C r s ∧ (track μ L p T).charge s (clockTemp μ s) ≤ r) ∧
    C T ≤ allowance μ T (Axial.timeX T) p P

variable [NeZero d] {ι : Type*} [Fintype ι] {A : Cloud ι d}
  {P : Space d} {L : Fin d → Space d} {δ : ℝ}

theorem Rich.admissible (hv : MomentFlow ν) (he : ν 0 = A.start)
    (ht : 0 < t) (hr : Rich A.start) (hδ : MinDiffusion A.start δ)
    (hL : ∀ i, L i i = 0)
    (hm : ∀ k, ∀ s ∈ Ioc 0 t, Matches L (prescribed A.start s) (tagFlow A k s))
    (hc : Charges A.start L t P) :
    Admissible ν A.start t (Axial.timeX t) P
      (chordInfo A.start δ ((d:ℝ)/order d) t) := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have hb := tag_logs_of_deriv hv.dim hs hδ (fun k =>
    tag_branch_derivative hv.dim hs hδ (A.z k)) ht
  obtain ⟨hβ,hβ',hi⟩ := chord_top hv.dim hs hδ
  intro p hp
  obtain ⟨C,h₀,hC,hD,hP⟩ := hc p hp
  have hv' := track_valid hv.dim hs hL hp t
  have hl (k : ι) : (track A.start L p t).Trace (tagFlow A k) t := by
    have hy := CommonLinear.prescribed_law hv.dim hs (dirac_second (A.z k)) zero_lt_one
    exact ⟨hr.law _,hy.prob,hy.second,hm k⟩
  have ha : (track A.start L p t).Account t A.p (tagFlow A) C :=
    account_of_cost hv he t h₀ hC hD
  have ht' : (track A.start L p t).p t = p := evolve_top p _
  have hI (i : Fin d) : tagInfo A (tagLogKernel A δ t) i ≤
      chordInfo A.start δ ((d:ℝ)/order d) t i :=
    tag_info_bound fun k => chord_tag_info hv.dim hs hδ hβ hβ' hi ht k i
      (tag_prepared hv.dim hs hδ ht k).1 (hb k).2
  have h := hv'.price_bound (P:=P) hv he ht rfl (Axial.timeX_pos ht).le hl ha
    (by rw [ht'];exact hP) (fun k => hr.tail (A.z k) _ ht)
    (fun k => hr.detect (A.z k) _ ht) hb hI
  rw [ht'] at h
  exact h

#print axioms Rich.admissible

end Dual

end
end Landau.Sharp
