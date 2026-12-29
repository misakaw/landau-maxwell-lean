module
public import Sharp.TriEntropy28Gibbs
public import Sharp.AlignOrthogonal28
public import Sharp.Pivot28FinitePaths
public import Landau.AtomGeometry
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt Landau.Sharp.Dual.Prompt.Pivot
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {k : Fin 3} {t : ℝ}

def reorder (k : Fin 3) : Space 3 ≃L[ℝ] Space 3 where
  toFun x i := x (Equiv.swap 0 k i)
  invFun x i := x (Equiv.swap 0 k i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem orth (k : Fin 3) : Align.Orthogonal (reorder k) := by
  intro x y
  exact Fintype.sum_equiv (Equiv.swap 0 k) _ _ fun _ => rfl

def facing (A : Cloud ι 3) (k : Fin 3) := A.moved (orth k).sim

theorem facing_p (A : Cloud ι 3) (k : Fin 3) : (facing A k).p = A.p := rfl

theorem facing_z (A : Cloud ι 3) (k : Fin 3) (i : ι) (j : Fin 3) :
    (facing A k).z i j = A.z i (Equiv.swap 0 k j) := by
  change (reorder k (A.z i) + (0:Space 3)) j = _
  rw [add_zero]
  rfl

theorem facing_raw (A : Cloud ι 3) (k i j : Fin 3) :
    rawMoment (facing A k).start i j =
    rawMoment A.start (Equiv.swap 0 k i) (Equiv.swap 0 k j) := by
  rw [rawMoment,rawMoment,(facing A k).integral_start,A.integral_start]
  simp only [facing_z,facing_p]

theorem facing_diff (A : Cloud ι 3) (k j : Fin 3) :
    diffusivity (facing A k).start j = diffusivity A.start (Equiv.swap 0 k j) := by
  rw [diffusivity,diffusivity,Landau.Velocity.diagonal,Landau.Velocity.diagonal,facing_raw]

theorem facing_zero (A : Cloud ι 3) (k : Fin 3) :
    diffusivity (facing A k).start 0 = diffusivity A.start k := by
  rw [facing_diff,Equiv.swap_apply_left]

theorem facing_standard (hA : Standard A.start) (k : Fin 3) :
    Standard (facing A k).start := by
  refine ⟨(facing A k).start_second,inferInstance,?_,?_,?_⟩
  · intro i
    have hh := hA.centered (Equiv.swap 0 k i)
    rw [firstMoment,A.integral_start] at hh
    rw [firstMoment,(facing A k).integral_start]
    simpa only [facing_z,facing_p] using hh
  · intro i j hij
    rw [facing_raw]
    exact hA.diagonalized _ _ (fun he => hij ((Equiv.swap 0 k).injective he))
  · exact (Fintype.sum_equiv (Equiv.swap 0 k) _ _ (fun i => facing_raw A k i i)).trans hA.trace

theorem facing_min (hm : MinDiffusion A.start (diffusivity A.start k)) :
    MinDiffusion (facing A k).start (diffusivity (facing A k).start 0) := by
  rw [facing_zero]
  exact ⟨hm.1,hm.2.1,fun i => (hm.2.2 _).trans_eq (facing_diff A k i).symm⟩

#print axioms facing_standard
#print axioms facing_min

end TriEntropy
end
end Landau.Sharp
