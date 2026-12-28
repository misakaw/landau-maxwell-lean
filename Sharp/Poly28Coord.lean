module
public import Sharp.Poly28Jet
public import Sharp.Poly28Maps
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

variable {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ (Trial d n))

def conjugate : Module.End ℝ (Trial d n) →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun A := (B.equivFun.toLinearMap.comp (A.comp B.equivFun.symm.toLinearMap)).toContinuousLinearMap
  map_add' := by
    intro A C
    apply ContinuousLinearMap.ext
    intro v
    change B.equivFun ((A+C) (B.equivFun.symm v)) =
      B.equivFun (A (B.equivFun.symm v)) + B.equivFun (C (B.equivFun.symm v))
    rw [LinearMap.add_apply,map_add]
  map_smul' := by
    intro a A
    apply ContinuousLinearMap.ext
    intro v
    change B.equivFun ((a • A) (B.equivFun.symm v)) =
      a • B.equivFun (A (B.equivFun.symm v))
    rw [LinearMap.smul_apply,map_smul]

theorem conjugate_cont {M : ℝ → Space d} {T : ℝ}
    (hM : ∀ i, ContinuousOn (fun t => M t i) (Icc 0 T)) :
    ContinuousOn (fun t => conjugate B (-op n (M t))) (Icc 0 T) := by
  have he (x : Space d) : conjugate B (-op n x) =
      -((∑ i, x i • conjugate B (opΔ n i)) + conjugate B (field d n)) := by
    rw [op,map_neg (conjugate B),map_add (conjugate B),map_sum (conjugate B)]
    exact congrArg Neg.neg (congrArg (fun T => T + conjugate B (field d n))
      (Finset.sum_congr rfl (fun i _ => map_smul (conjugate B) (x i) (opΔ n i))))
  simp only [he]
  apply ContinuousOn.neg
  apply ContinuousOn.add _ continuousOn_const
  exact continuousOn_finsetSum _ fun i _ =>
    (hM i).smul (continuousOn_const (c:=conjugate B (opΔ n i)))

theorem basis_expansion (x : ι → ℝ) :
    (fun v => ∑ i, x i * (B i).val v) = (B.equivFun.symm x).val := by
  have he := B.sum_equivFun (B.equivFun.symm x)
  rw [LinearEquiv.apply_symm_apply] at he
  funext v
  have hh := congrArg (fun f : Trial d n => f.val v) he
  simp only [trial_sum,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] at hh
  exact hh

theorem jet_of_coeff {S : Set ℝ} {x : ℝ → ι → ℝ} {y : ι → ℝ}
    (hx : HasDerivWithinAt x y S t) :
    Jet S t (fun u => (B.equivFun.symm (x u)).val) (B.equivFun.symm y).val := by
  have h := Jet.sum (F:=fun i s v => x s i * (B i).val v)
    (f:=fun i v => y i * (B i).val v) Finset.univ
    (fun i _ => Jet.term (hasDerivWithinAt_pi.mp hx i) (trial_poly (B i)))
  have he : (fun s v => ∑ i, x s i * (B i).val v) = fun s => (B.equivFun.symm (x s)).val :=
    funext fun s => basis_expansion B (x s)
  rw [he,basis_expansion B y] at h
  exact h

#print axioms conjugate_cont
#print axioms jet_of_coeff

end Dual

end
end Landau.Sharp
