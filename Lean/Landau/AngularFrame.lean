module

public import Landau.Exterior

@[expose] public section

/-!
# Angular derivatives in an ambient orthonormal frame

F represents a rotation derivative. A is the array of two successive
rotations. The two indices of A are ordered pairs. The intermediate
array U differentiates F in projected coordinate directions.
-/

namespace Landau.Angular.Jet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} (z : Jet d)
def F : Arr d := wedge z.n z.g
def U (a : Fin d) : Arr d := fun i j =>
  wedge z.n (z.H a) i j + wedge (proj z.n a) z.g i j
def A (i j k l : Fin d) := wedge z.n (fun a => z.U a k l) i j

structure Frame : Prop extends z.Tangent where
  symm : ∀ i j, z.H i j = z.H j i

variable {z}
namespace Frame
variable (h : z.Frame)
include h

theorem normal_gradient : dot z.n z.g = 0 := by rw [dot_comm,h.grad]
theorem normal_hessian (a : Fin d) : dot z.n (z.H a) = 0 := by rw [dot_comm]; exact h.hess a
theorem normal_proj (a : Fin d) : dot z.n (proj z.n a) = 0 := by
  rw [dot_proj,h.unit,mul_one,sub_self]
theorem tangent_proj (a : Fin d) : dot (proj z.n a) z.g = z.g a := by
  rw [proj_dot,h.normal_gradient,mul_zero,sub_zero]

theorem norm_F : contract z.F z.F = z.V := by
  unfold F V
  rw [contract_wedge,h.unit,h.grad,one_mul,mul_zero,sub_zero]

theorem normal_U (k l : Fin d) : dot z.n (fun a => z.U a k l) = 0 := by
  have he : dot z.n (fun a => z.U a k l) =
      z.n k * dot z.n (z.H l) - z.n l * dot z.n (z.H k) +
        dot z.n (proj z.n k) * z.g l - dot z.n (proj z.n l) * z.g k := by
    unfold dot U wedge
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h.symm a l, h.symm a k,proj_symm z.n a k,proj_symm z.n a l]
    ring
  rw [he,h.normal_hessian,h.normal_hessian,h.normal_proj,h.normal_proj]
  ring

theorem norm_U (a : Fin d) : contract (z.U a) (z.U a) =
    dot (z.H a) (z.H a) + dot (proj z.n a) (proj z.n a) * z.V - z.g a * z.g a := by
  unfold U V
  rw [contract_add,contract_add_right,contract_add_right]
  simp only [contract_wedge,h.unit,h.normal_proj, h.normal_hessian,
    h.normal_gradient, h.tangent_proj,h.grad, dot_comm (proj z.n a) z.n,
    dot_comm z.g (proj z.n a)]
  ring

theorem F_dot_U (a : Fin d) :
    contract z.F (z.U a) = dot z.g (z.H a) := by
  unfold F U
  rw [contract_add_right,contract_wedge,contract_wedge,h.unit,h.normal_proj,h.normal_gradient,h.grad]
  ring

theorem norm_A (k l : Fin d) :
    contract (fun i j => z.A i j k l) (fun i j => z.A i j k l) =
      ∑ a, z.U a k l * z.U a k l := by
  unfold A
  rw [contract_wedge,h.unit,h.normal_U,one_mul,zero_mul,sub_zero]
  rfl

theorem F_dot_A (k l : Fin d) :
    contract z.F (fun i j => z.A i j k l) = ∑ a, z.g a * z.U a k l := by
  unfold A F
  rw [contract_wedge,h.unit,h.normal_U,one_mul,zero_mul,sub_zero]
  rfl

theorem column_A (i : Fin d) : (∑ j, z.n j * z.U i j i) = z.H i i := by
  have he : (∑ j, z.n j * z.U i j i) =
      (∑ j, z.n j * wedge z.n (z.H i) j i) +
      dot z.n (proj z.n i) * z.g i - proj z.n i i * dot z.n z.g := by
    unfold U dot wedge
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,trace_contraction,h.unit,h.normal_hessian,h.normal_proj,h.normal_gradient]
  ring

/-- The trace of two successive rotations is the intrinsic Laplacian. -/
theorem trace_A : half (fun i j => z.A i j i j) = z.D := by
  have hsk (i j : Fin d) : z.U i i j = -z.U i j i := by
    unfold U
    rw [wedge_swap _ _ i j,wedge_swap _ _ i j]
    ring
  have he : (fun i j => z.A i j i j) =
      fun i j => z.n i * z.U j i j + z.n j * z.U i j i := by
    funext i j
    dsimp [A,wedge]
    rw [hsk i j]
    ring
  rw [he, half_add, half_swap (fun i j => z.n j * z.U i j i)]
  unfold half
  simp_rw [h.column_A]
  unfold D tr
  ring

/-- Frobenius norm of all second rotations. -/
theorem sum_norm_A :
    half (fun k l => contract (fun i j => z.A i j k l) (fun i j => z.A i j k l)) =
      z.B + ((d:ℝ)-1-1)*z.V := by
  simp_rw [h.norm_A]
  rw [half_sum Finset.univ (fun a k l => z.U a k l * z.U a k l)]
  change (∑ a, contract (z.U a) (z.U a)) = _
  simp_rw [h.norm_U]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
  change z.B + pair (proj z.n) (proj z.n)*z.V - z.V = _
  rw [proj_norm h.unit]
  ring

theorem sum_F_dot_A :
    half (fun k l => z.F k l * contract z.F (fun i j => z.A i j k l)) = z.T := by
  simp_rw [h.F_dot_A]
  have he : half (fun k l => z.F k l * ∑ a, z.g a * z.U a k l) =
      half (fun k l => ∑ a, z.g a * (z.F k l * z.U a k l)) := by
    refine half_congr fun k l => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,half_sum Finset.univ (fun a k l => z.g a * (z.F k l * z.U a k l))]
  simp_rw [half_mul]
  change (∑ a, z.g a * contract z.F (z.U a)) = _
  simp_rw [h.F_dot_U]
  exact trace_pair _ _

end Frame
end
end Landau.Angular.Jet
