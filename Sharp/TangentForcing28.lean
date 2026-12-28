module
public import Sharp.TangentSpin28
public import Sharp.TangentRotation28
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


theorem loadStep_apply (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (t : ℝ)
    (x : Space (q+1)) (y : Axis (q+1) → ℝ) (k : Fin (q+1)) :
    loadStep j c v t x y k =
      Real.sqrt (2*bath j c t k) * y (.inl k) +
      Real.sqrt (2/q) * ∑ i : Fin q, dot (angular j (j.succAbove i)) y *
        ((if j.succAbove i = k then v j else 0) -
          (if j = k then side j x i + side j v i else 0)) := by
  rw [loadStep_eq]
  simp [Pi.add_apply,Finset.sum_apply,smul_eq_mul,e,mul_ite,mul_comm]

theorem loadStep_hot (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (t : ℝ)
    (x : Space (q+1)) (y : Axis (q+1) → ℝ) :
    loadStep j c v t x y j =
      Real.sqrt (2*axial q c t) * y (.inl j) -
      Real.sqrt (2/q) * ∑ i : Fin q, dot (angular j (j.succAbove i)) y *
        (side j x i + side j v i) := by
  rw [loadStep_apply]
  simp only [bath,ite_true,ite_eq_right (Fin.succAbove_ne j _),zero_add,mul_neg,
    Finset.sum_neg_distrib,sub_eq_add_neg]

theorem loadStep_cold (j : Fin (q+1)) (c : ℝ) (v : Space (q+1)) (t : ℝ)
    (x : Space (q+1)) (y : Axis (q+1) → ℝ) (i : Fin q) :
    loadStep j c v t x y (j.succAbove i) =
      Real.sqrt (2*base q) * y (.inl (j.succAbove i)) +
      Real.sqrt (2/q) * v j * dot (angular j (j.succAbove i)) y := by
  rw [loadStep_apply]
  simp only [bath,ite_eq_right (Fin.succAbove_ne j i),ite_eq_right (Fin.succAbove_ne j i).symm,
    Fin.succAbove_inj,sub_zero,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

end Tangent

end
end Landau.Sharp
