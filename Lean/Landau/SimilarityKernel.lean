module

public import Landau.Similarity

@[expose] public section

/-! The full two-particle weak kernel is invariant under Euclidean similarities. -/

namespace Landau.Velocity.Similarity
open MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {d : ℕ} {φ : Space d → ℝ} (P : Similarity d)
  (i j : Fin d) (x y : Space d)

theorem D_act (hφ : ContDiff ℝ ∞ φ) :
    D i (φ ∘ P.act) x = ∑ a, P.entry a i * D a φ (P.act x) := by
  unfold D
  rw [((hφ.differentiable (by simp) _).hasFDerivAt.comp x (P.hasFDeriv x)).fderiv]
  exact (expand_linear (fderiv ℝ φ (P.act x)).toLinearMap (P.L (e i))).symm

theorem D_pull (hφ : ContDiff ℝ ∞ φ) :
    (∑ j, P.entry i j * D j (φ ∘ P.act) x) = P.factor * D i φ (P.act x) := by
  simp_rw [fun k => P.D_act k x hφ,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,P.rows]
  simp

theorem DD_act (hφ : ContDiff ℝ ∞ φ) :
    D i (D j (φ ∘ P.act)) x =
      ∑ b, ∑ a, P.entry b j * (P.entry a i * D a (D b φ) (P.act x)) := by
  let F (b : Fin d) := fun z => P.entry b j * (D b φ ∘ P.act) z
  have he : D j (φ ∘ P.act) = fun z => ∑ b, F b z := funext fun z => P.D_act j z hφ
  rw [he,D_sum i x _ F (fun b _ => contDiff_const.mul ((smooth_D b hφ).comp P.smooth))]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold F
  rw [D_mul i x contDiff_const ((smooth_D b hφ).comp P.smooth),D_const,zero_mul,zero_add,
    P.D_act i x (smooth_D b hφ),Finset.mul_sum]

theorem drift (hφ : ContDiff ℝ ∞ φ) :
    (∑ i, (x i-y i)*D i (φ ∘ P.act) x) =
      ∑ i, (P.act x i-P.act y i)*D i φ (P.act x) := by
  simp_rw [fun k => P.D_act k x hφ,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  change (∑ j, (x-y) j * P.entry a j) = (P.act x - P.act y) a
  simp_rw [mul_comm ((x-y) _),P.coord,P.diff]

theorem tensor_push :
    (∑ k, ∑ l, tensor x k l * (P.entry i k * P.entry j l)) = tensor (P.L x) i j := by
  have he (k l : Fin d) :
      tensor x k l * (P.entry i k * P.entry j l) =
        ((if k = l then r2 x * (P.entry i k * P.entry j k) else 0)
        - (P.entry i k * x k) * (P.entry j l * x l)) / order d := by
    unfold tensor
    by_cases h : k = l
    · subst l; simp only [ite_true]; ring
    simp only [h,ite_false]; ring
  simp only [he,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,← Finset.mul_sum,← Finset.sum_mul,P.rows,P.coord]
  rw [tensor,P.square]
  split <;> ring

theorem interchange (f : Fin d → Fin d → Fin d → Fin d → ℝ) :
    (∑ i, ∑ j, ∑ b, ∑ a, f i j b a) = ∑ a, ∑ b, ∑ i, ∑ j, f i j b a := by
  calc
    _ = ∑ i, ∑ b, ∑ j, ∑ a, f i j b a :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ j, ∑ a, f i j b a := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ i, ∑ j, f i j b a := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun a i => ∑ j, f i j b a)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem hessian (hφ : ContDiff ℝ ∞ φ) :
    (∑ i, ∑ j, tensor (x-y) i j * D i (D j (φ ∘ P.act)) x) =
      ∑ i, ∑ j, tensor (P.act x-P.act y) i j * D i (D j φ) (P.act x) := by
  simp_rw [fun a b => P.DD_act a b x hφ,Finset.mul_sum]
  rw [interchange,P.diff]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← P.tensor_push a b (x-y),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem kernel_eq (hφ : ContDiff ℝ ∞ φ) :
    collisionKernel (φ ∘ P.act) x y = collisionKernel φ (P.act x) (P.act y) := by
  unfold collisionKernel
  rw [P.drift x y hφ,P.hessian x y hφ]

end
end Landau.Velocity.Similarity
