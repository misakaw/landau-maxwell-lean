module

public import Landau.Weak

@[expose] public section

/-!
# Rotation representation of the backward generator

All sums run over ordered pairs. The factor 1/2 occurs in the rotational
part of the weights, once for each pair.
-/

namespace Landau.Velocity
open MeasureTheory Angular Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {d : ℕ} (M : Fin d → ℝ) (φ : Space d → ℝ) (v : Space d)

def backward (v : Space d) := laplace (weights M (order d)) φ v - euler φ v

def tensorPart (i j : Fin d) :=
  (v j)^2 * D i (D i φ) v - v i*v j * D i (D j φ) v +
    ((if i = j then 1 else 0 : ℝ) - 1) * (v i * D i φ v)

variable {φ}

theorem rot_tensorPart (i j : Fin d) (hφ : ContDiff ℝ ∞ φ) :
    rot i j (rot i j φ) v = tensorPart φ v i j + tensorPart φ v j i := by
  change v i * D j (rot i j φ) v - v j * D i (rot i j φ) v = _
  rw [D_rot i j j v hφ,D_rot i j i v hφ]
  unfold rot tensorPart
  by_cases he : i = j
  · subst j
    simp
    ring
  · simp [he,Ne.symm he]
    ring

theorem half_rot_tensor (hφ : ContDiff ℝ ∞ φ) :
    half (fun i j => rot i j (rot i j φ) v) = ∑ i, ∑ j, tensorPart φ v i j := by
  simp_rw [fun i j => rot_tensorPart v i j hφ]
  rw [half_add,half_swap (tensorPart φ v)]
  unfold half
  ring

theorem tensor_row (i : Fin d) (hd : 2 ≤ d) :
    (1/order d) * (∑ j, tensorPart φ v i j) =
      (∑ j, tensor v i j * D i (D j φ) v) - v i * D i φ v := by
  have hq := order_pos hd
  have h₁ : (∑ j, tensorPart φ v i j) =
      r2 v * D i (D i φ) v - (∑ j, v i * v j * D i (D j φ) v) -
        order d * (v i * D i φ v) := by
    unfold tensorPart
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul]
    simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    unfold r2 order
    ring
  have h₂ : (∑ j, tensor v i j * D i (D j φ) v) =
      (r2 v * D i (D i φ) v - ∑ j, v i * v j * D i (D j φ) v) / order d := by
    simp only [tensor,div_mul_eq_mul_div,← Finset.sum_div,sub_mul,
      Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [h₁,h₂]
  field_simp

theorem laplace_weights :
    laplace (weights M (order d)) φ v =
      (∑ i, M i * D i (D i φ) v) + (1/order d) * half (fun i j => rot i j (rot i j φ) v) := by
  unfold laplace
  rw [sum_weights]
  rfl

theorem backward_expansion (hd : 2 ≤ d) (hφ : ContDiff ℝ ∞ φ) :
    backward M φ v = (∑ i, ∑ j, (tensor v i j + if i = j then M i else 0) *
        D i (D j φ) v) - 2 * ∑ i, v i * D i φ v := by
  unfold backward
  rw [laplace_weights,half_rot_tensor v hφ,Finset.mul_sum]
  simp_rw [fun i => tensor_row (φ := φ) v i hd]
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_sub_distrib,euler]
  ring

end
end Landau.Velocity
