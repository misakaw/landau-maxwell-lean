module
public import Sharp.March29Operator
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n : ℕ} {T t : ℝ} {ν : Curve d} {M : ℝ → Space d}
    {W : ℝ → Hot.Form d} {z : Space d} {k : Fin d}
    {f g : Space d → ℝ}

/-- Evaluation on polynomial tests. Linearity is used only on that
subspace, even at the singular initial time. -/
structure Readout (d : ℕ) where
  eval : (Space d → ℝ) → ℝ
  add : ∀ ⦃n f g⦄, Poly (d:=d) n f → Poly n g →
    eval (fun x => f x + g x) = eval f + eval g
  mul : ∀ ⦃n f⦄, Poly (d:=d) n f → ∀ a : ℝ, eval (fun x => a*f x) = a*eval f

namespace Readout

variable (U : Readout d)

def lin (n : ℕ) : Trial d n →ₗ[ℝ] ℝ where
  toFun p := U.eval p.val
  map_add' p q := U.add (trial_poly p) (trial_poly q)
  map_smul' a p := U.mul (trial_poly p) a

@[simp] theorem lin_val (p : Trial d n) : U.lin n p = U.eval p.val := rfl

theorem zero : U.eval (fun _ => 0) = 0 := by
  simpa using U.mul (Poly.const 0 1) 0

def fromLaw (hν : Law M ν) (s : ℝ) (hs : 0 ≤ s) : Readout d where
  eval p := ∫ v, p v ∂ν s
  add := by intro n f g hf hg; exact integral_add (hν.integrable hf _ hs) (hν.integrable hg _ hs)
  mul := by intro n f hf a; exact integral_const_mul a _

def fromForm (U : Hot.Form d) : Readout d where
  eval p := 2*U p
  add := by intro n f g hf hg; rw [Hot.form_add,mul_add]
  mul := by intro n f hf a; rw [Hot.form_mul,mul_left_comm]

end Readout

def dualPair (n : ℕ) (U V : Readout d) : Test d n →ₗ[ℝ] ℝ :=
  (U.lin n).coprod (V.lin n)

theorem dualPair_eval (U V : Readout d) (p : Test d n) :
    dualPair n U V p = U.eval p.1.val + V.eval p.2.val := rfl

theorem dualPair_generator (U V : Readout d) (k : Fin d) (z m : Space d)
    (p : Test d n) :
    dualPair n U V (coupled n k z m p) =
      U.eval (Velocity.backward m p.1.val) + 4/order d * U.eval (Hot.twist k z p.2.val)
      + V.eval (Velocity.backward m p.2.val) := by
  rw [coupled_apply]
  change U.lin n (op n m p.1 + (4/order d : ℝ) • Hot.twirl n k z p.2) + V.lin n (op n m p.2) = _
  rw [map_add,map_smul,Readout.lin_val,Readout.lin_val,Readout.lin_val,Hot.twirl_val,
    op_val,op_val,smul_eq_mul]

#print axioms dualPair_generator

end March
end
end Landau.Sharp
