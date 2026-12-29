module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March
variable {d : ℕ}

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {T t : ℝ}
variable {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ V)
variable {A : ℝ → Module.End ℝ V}

/-- Coordinates of the adjoint evolution on a finite test space. -/
def adjoint : Module.End ℝ V →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun Q := ContinuousLinearMap.pi fun i =>
    ∑ j, B.equivFun (Q (B i)) j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)
  map_add' Q R := by
    apply ContinuousLinearMap.ext
    intro f
    funext i
    simp only [LinearMap.add_apply,map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib,
      _root_.add_apply,ContinuousLinearMap.pi_apply]
  map_smul' a Q := by
    apply ContinuousLinearMap.ext
    intro f
    funext i
    simp only [LinearMap.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_smul,
      ← Finset.smul_sum,_root_.smul_apply,ContinuousLinearMap.pi_apply,
      RingHom.id_apply]

def values (x : V →ₗ[ℝ] ℝ) : ι → ℝ := fun i => x (B i)

theorem expansion (x : V →ₗ[ℝ] ℝ) (u : V) :
    ∑ i, B.equivFun u i * values B x i = x u := by
  have hh := congrArg x (B.sum_equivFun u)
  simpa only [map_sum,map_smul,smul_eq_mul,values] using hh

theorem adjoint_values (Q : Module.End ℝ V) (x : V →ₗ[ℝ] ℝ) (i : ι) :
    adjoint B Q (values B x) i = x (Q (B i)) := by
  simp only [adjoint,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearMap.pi_apply,
    _root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  exact expansion B x _

inductive Regular (T : ℝ) : (ℝ → Module.End ℝ V) → Prop
  | constant (Q) : Regular T (fun _ => Q)
  | mul {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 T)) (Q) :
      Regular T (fun t => f t • Q)
  | add {A C} (a : Regular T A) (b : Regular T C) : Regular T (fun t => A t + C t)

theorem Regular.cont (h : Regular T A) :
    ContinuousOn (fun t => adjoint B (A t)) (Icc 0 T) := by
  induction h with
  | constant => exact continuousOn_const
  | mul h Q =>
    simp only [map_smul]
    exact h.smul continuousOn_const
  | add _ _ ih ig =>
    simp only [map_add]
    exact ih.add ig

theorem Regular.sum {α : Type*} {U : α → ℝ → Module.End ℝ V} (s : Finset α)
    (h : ∀ i ∈ s, Regular T (U i)) : Regular T (fun t => ∑ i ∈ s, U i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .constant _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

#print axioms adjoint_values
#print axioms Regular.cont

end March
end
end Landau.Sharp
