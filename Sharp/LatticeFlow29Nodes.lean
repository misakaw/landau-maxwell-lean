module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow

variable {Ω : Type} (V : Submodule ℝ (Ω → ℝ))

def point (x : Ω) : Module.Dual ℝ V := (LinearMap.proj x).comp V.subtype

def Interpolates {ι : Type} [Fintype ι] (x : ι → Ω) (f : ι → V) : Prop :=
  ∀ ⦃p : Ω → ℝ⦄, p ∈ V → ∀ y, ∑ i, (f i).val y * p (x i) = p y

/-- Finite nodes for all evaluations on an arbitrary finite dimensional
test space. No positivity of the coefficients is asserted. -/
theorem nodes [FiniteDimensional ℝ V] :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Ω) (f : ι → V), Interpolates V x f := by
  classical
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range (point V)) := by
    intro L _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro p hp
    have hz : p = 0 := by
      refine Subtype.ext (funext fun z => ?_)
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hp z)
    rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨ι,x,_,hx,hi⟩ := exists_linearIndependent' ℝ (point V)
  have hb : ⊤ ≤ Submodule.span ℝ (range (point V ∘ x)) := hx.symm ▸ hs
  let b := Module.Basis.mk hi hb
  let : Finite ι := hi.finite
  let : Fintype ι := Fintype.ofFinite ι
  let e := Module.evalEquiv ℝ V
  let f : ι → V := fun i => e.symm (b.dualBasis i)
  refine ⟨ι,inferInstance,x,f,?_⟩
  intro p hp y
  let u : V := ⟨p,hp⟩
  have hr : ∑ i, p (x i) • f i = u := by
    apply e.injective
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (b.dualBasis.sum_repr (e u))
    rw [map_smul, show e (f i) = b.dualBasis i from e.apply_symm_apply _,b.dualBasis_repr]
    have he : e u (b i) = p (x i) := by rw [show b i = point V (x i) from Module.Basis.mk_apply hi _ i]; rfl
    rw [he]
  have h := congrArg (point V y) hr
  rw [map_sum] at h
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    show point V y (p (x i) • f i) = (f i).val y * p (x i) by
      rw [map_smul,smul_eq_mul,mul_comm]; rfl)] at h
  exact h

#print axioms nodes

end LatticeFlow
end
end Landau.Sharp
