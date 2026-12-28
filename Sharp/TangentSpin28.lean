module
public import Sharp.TangentAxes28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


theorem angular_sum (j : Fin d) (p : Edge d) (G : Fin d → Space d) :
    (∑ i, angular j i (.inr p) • G i) =
      (if j = p.val.1 then G p.val.2 else 0) -
      (if j = p.val.2 then G p.val.1 else 0) := by
  rcases p with ⟨⟨k,l⟩,h⟩
  simp only [angular,Prod.mk.injEq,sub_smul,Finset.sum_sub_distrib]
  by_cases hk : j = k <;> by_cases hl : j = l <;>
    simp [hk,hl,ite_smul,(show k ≠ l from h.ne),(show l ≠ k from h.ne')]

theorem spin_all (j : Fin d) (i k : Fin d) (v x : Space d) :
    (if j = i then Moving.spin j 0 v j k x else 0) -
    (if j = k then Moving.spin j 0 v j i x else 0) = Moving.spin j 0 v i k x := by
  by_cases hi : j = i
  · subst i
    simp [Moving.spin]
  by_cases hk : j = k
  · subst k
    simp [hi,Moving.spin]
  have h : Moving.spin j 0 v i k x = 0 := by
    simp [Moving.spin,Moving.axialPart,Ne.symm hi,Ne.symm hk,fromAtom,Moving.start,
      stretch,Atom.width]
  simp [hi,hk,h]

theorem spin_sum (j : Fin (q+1)) (p : Edge (q+1)) (v x : Space (q+1)) :
    (∑ i : Fin q, angular j (j.succAbove i) (.inr p) •
      Moving.spin j 0 v j (j.succAbove i) x) = Moving.spin j 0 v p.val.1 p.val.2 x := by
  have h := angular_sum j p (fun i => Moving.spin j 0 v j i x)
  rw [Fin.sum_univ_succAbove _ j,spin_all] at h
  simpa only [show Moving.spin j 0 v j j x = 0 by simp [Moving.spin],smul_zero,zero_add] using h

theorem spin_load (j : Fin (q+1)) (v x : Space (q+1)) (y : Axis (q+1) → ℝ) :
    (∑ p : Edge (q+1), y (.inr p) • Moving.spin j 0 v p.val.1 p.val.2 x) =
      ∑ i : Fin q, dot (angular j (j.succAbove i)) y •
        (v j • e (j.succAbove i) - (side j x i + side j v i) • e j) := by
  simp only [← spin_sum j _ v x,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul,spin_j v x (Fin.succAbove_ne j i)]
  simp [dot,Fintype.sum_sum_type,angular,side,mul_comm]

def loadStep (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (t : ℝ)
    (x : Space (q+1)) (y : Axis (q+1) → ℝ) :=
  ∑ a, y a • coeff j c v a t x

theorem loadStep_eq (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (t : ℝ)
    (x : Space (q+1)) (y : Axis (q+1) → ℝ) :
    loadStep j c v t x y =
      (∑ i, y (.inl i) • Real.sqrt (2*bath j c t i) • e i) +
      Real.sqrt (2/q) • ∑ i : Fin q, dot (angular j (j.succAbove i)) y •
        (v j • e (j.succAbove i) - (side j x i + side j v i) • e j) := by
  rw [loadStep,Fintype.sum_sum_type,← spin_load,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff,fields,order_eq,smul_comm]

end Tangent

end
end Landau.Sharp
