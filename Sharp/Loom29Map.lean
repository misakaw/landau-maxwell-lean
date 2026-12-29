module
public import Sharp.Loom29Power
public import Sharp.March29Adjoint
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Loom

variable {ι Ω Λ : Type*} [Fintype ι] [Fintype Ω] [Fintype Λ]
  {n : ℕ} {s h : ℝ}
def actionLin : Table ι →ₗ[ℝ] (Row ι →L[ℝ] Row ι) where
  toFun A := ContinuousLinearMap.pi fun i =>
    ∑ j, A i j • (ContinuousLinearMap.proj j : Row ι →L[ℝ] ℝ)
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro f
    funext i
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,
      _root_.add_apply,ContinuousLinearMap.pi_apply]
  map_smul' c A := by
    apply ContinuousLinearMap.ext
    intro f
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,
      _root_.smul_apply,ContinuousLinearMap.pi_apply,RingHom.id_apply]

def action : Table ι →L[ℝ] (Row ι →L[ℝ] Row ι) := actionLin.toContinuousLinearMap

theorem action_eq (A : Table ι) (x : Row ι) : action A x = applyTo A x := by
  change actionLin A x = _
  funext i
  simp only [actionLin,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearMap.pi_apply,
    _root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,applyTo]

theorem update [DecidableEq ι] (A : Table ι) (x : Row ι) (h : ℝ) :
    action (eye + h • A) x = x + h • action A x := by
  rw [map_add,map_smul,_root_.add_apply,_root_.smul_apply,action_eq,eye_apply]

theorem atWord_action (n : ℕ) (A : Table ι) (x : Row ι) :
    atWord n (applyTo A x) = action (power n A) (atWord n x) := by
  classical
  rw [action_eq,atWord_apply]

#print axioms update
#print axioms atWord_action

end Loom
end
end Landau.Sharp
