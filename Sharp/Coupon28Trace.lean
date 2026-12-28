module
public import Sharp.Coupon28Fee
public import Sharp.Weight28Ready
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

variable {p : Space d} {k : Fin d} {T : ℝ} {ι : Type*} [Fintype ι]
    {A : Cloud ι d}

theorem indices (h : missing k i j ≠ 0) : i ≠ k ∧ j ≠ k ∧ i ≠ j := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    simp [missing,star] at h
  · rintro rfl
    simp [missing,star] at h
  rintro rfl
  simp [missing,star_diag,off_diag] at h

theorem ready (hd : 2 ≤ d) (hs : Standard μ) (hp : ∀ i, 0 < p i)
    (he : Level k p) (T : ℝ) : Ready (track μ (star k) p T) k T where
  valid := track_valid hd hs (star_diag _) hp _
  mask := rfl
  level _ _ i j hi hj := by simp only [track,evolve,he i j hi hj]

theorem provision_deriv (μ : Measure (Space d)) (p : Space d) (T : ℝ)
    (v : Space d) (i j : Fin d) (t : ℝ) :
    HasDerivAt (provision μ p T v i j) (supplement μ p i j) t := by
  have hh := (((hasDerivAt_id' t).mul_const (supplement μ p i j)).const_add
    (evolve p T 0 i * v j + evolve p T 0 j * v i))
  rw [one_mul] at hh
  exact hh

theorem physical_trace [NeZero d] (hd : 2 ≤ d) (hs : Standard A.start) (hr : Rich A.start)
    (hk : ∀ i, Velocity.diagonal A.start i ≤ Velocity.diagonal A.start k)
    (hp : ∀ i, 0 < p i) (T : ℝ) (a : ι) :
    Trace (track A.start (star k) p T) (tagFlow A a) k T
      (provision A.start p T (vSq (A.z a))) := by
  have hy := CommonLinear.prescribed_law hd hs (dirac_second (A.z a)) zero_lt_one
  refine ⟨hr.law _,hy.prob,hy.second,?_⟩
  intro i j h
  have ht := cold_positive hd hs hk (indices h).1
  refine ⟨?_,?_,fun s hs' => ⟨_,provision_deriv _ _ _ _ _ _ _,
    supplement_bound hd hs hp hs' ht j⟩⟩
  · have hz : tagFlow A a 0 = Measure.dirac (A.z a) := System.curve_zero _ _
    rw [hz,integral_dirac]
    simp only [input,track,provision,vSq,zero_mul,add_zero,le_refl]
  exact fun t _ => (provision_deriv _ _ _ _ _ _ t).continuousAt.continuousWithinAt

#print axioms physical_trace

end Turn

end Dual

end
end Landau.Sharp
