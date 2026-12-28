module
public import Sharp.PeakCeiling28
public import Sharp.PeakSlope28
public import Sharp.PeakLinear28
public import Sharp.PeakCovariance28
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


variable [NeZero d]

/-- If the sharp short-time value is exceeded then the all-time
supremum is attained at positive time by a compactified finite cloud.
The value is the negative left entropy derivative with the physical
prefactor. -/
theorem attain (hd : 2 ≤ d) (hbest : (d:ℝ)+1 < Twin.bestConstant d) :
    ∃ m : ℕ, m ≤ d*d+d+2 ∧ ∃ (x : Point m d) (t : ℝ),
      Approachable x ∧ 0 < t ∧ scale t ≤ 13/16 ∧ value x t = Twin.bestConstant d := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨m,hm,x,t,B,τ,ht,hc,hs,hτ,hx,hb⟩ := maximizing_clouds hd E hbest
  have hv : Approachable x := ⟨B,fun n => (hs n).2,hx⟩
  have h := best_slope hd E ht τ (fun n => (B n).start) hτ hs hb (entropyAt (lawAt x))
    (entropy_limit hd E (fun n => (hs n).2) hx)
  exact ⟨m,hm,x,t,hv,ht,hc,tendsto_nhds_unique (value_limit hd hv ht) h⟩

/-- An equivalent criterion. No limits of optimized quantities remain
in the condition, only one-sided derivatives at individual points. -/
theorem peak_iff (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔
      ∀ (m : ℕ), m ≤ d*d+d+2 → ∀ (x : Point m d), Approachable x →
        ∀ t : ℝ, 0 < t → scale t ≤ 13/16 → value x t ≤ (d:ℝ)+1 := by
  constructor
  · intro h m _ x hx t ht _
    exact (value_le hd hx ht).trans_eq h
  · intro h
    have hl := (Twin.proposition_eight hd).1
    by_contra! hn
    obtain ⟨m,hm,x,t,hx,ht,hc,he⟩ := attain hd (lt_of_le_of_ne hl (Ne.symm hn))
    exact hn (le_antisymm (he.symm.trans_le (h m hm x hx t ht hc)) hl)

/-- The linear evolution in this criterion has initial mass one, zero
mean and covariance bounded by the temperature as quadratic forms. -/
theorem relaxed_pair {x : Point m d} (hd : 2 ≤ d) (hx : Valid x) :
    IsProbabilityMeasure (origin x) ∧ SecondMoments (origin x) ∧
    (∀ i, firstMoment (origin x) i = 0) ∧
    (∀ w : Space d, (∫ v, (vdot w v)^2 ∂origin x) ≤ ∑ i, temp x i * (w i)^2) ∧
    Standard (reference x) ∧ (∀ i, diagonal (reference x) i = temp x i) ∧
    lawAt x 0 = origin x ∧ LinearLaw (prescribed (reference x)) (lawAt x) :=
  ⟨origin_prob hx,origin_second x,center hx,projected_le hx,ref_standard hx,
    ref_temp hx,initial x,linear hd hx⟩

#print axioms attain
#print axioms peak_iff
#print axioms relaxed_pair

end Peak

end
end Landau.Sharp
