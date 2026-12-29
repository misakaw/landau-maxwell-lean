module
public import Sharp.Seed29Generator
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Seed
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y a : Space d} {i j k : Fin d}

def genOp (n : ℕ) (A : Mat d) (a : Space d) : Module.End ℝ (Trial d n) :=
  (∑ i, ∑ j, A i j • opX n j i) + ∑ i, a i • opΔ n i

theorem genOp_val (A : Mat d) (a : Space d) (p : Trial d n) :
    (genOp n A a p).val = gen A a p.val := by
  funext x
  simp only [genOp,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_add,trial_sum,Submodule.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem gen_add (A : Mat d) (a : Space d) (hf : Poly n f) (hg : Poly n g) :
    gen A a (fun x => f x+g x) = fun x => gen A a f x+gen A a g x := by
  let p : Trial d n := ⟨f,hf⟩
  let q : Trial d n := ⟨g,hg⟩
  have ht := congrArg Subtype.val (map_add (genOp n A a) p q)
  rw [genOp_val,Submodule.coe_add,Submodule.coe_add,genOp_val,genOp_val] at ht
  exact ht

theorem gen_mul (A : Mat d) (a : Space d) (hf : Poly n f) (c : ℝ) :
    gen A a (fun x => c*f x) = fun x => c*gen A a f x := by
  let p : Trial d n := ⟨f,hf⟩
  have ht := congrArg Subtype.val (map_smul (genOp n A a) c p)
  rw [genOp_val,Submodule.coe_smul,Submodule.coe_smul,genOp_val] at ht
  exact ht

def flowY (A : Mat d) (Y : Space d) (i : Fin d) := ∑ j, A i j * Y j

def flowQ (A : Mat d) (a : Space d) (Q : Mat d) (i j : Fin d) :=
  (∑ l, A i l * Q l j) + (∑ l, Q i l * A j l) + (if i=j then 2*a i else 0)

theorem contract (A : Mat d) (a : Space d) (Q : Mat d) (Y : Space d) (i : Fin d)
    (D E : Space d) (H K : ℝ) :
    (∑ l, A i l*(Y l*H+∑ j, Q l j * D j)) +
      (Y i*K+∑ j, Q i j*(E j+∑ k, A k j * D k)) + 2*a i*D i =
      flowY A Y i*H + Y i*K + ∑ j, (flowQ A a Q i j * D j + Q i j*E j) := by
  have hu : (∑ l, A i l * ∑ j, Q l j * D j) =
      ∑ j, (∑ l, A i l * Q l j)*D j := by
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  have hv : (∑ j, Q i j * ∑ k, A k j * D k) =
      ∑ k, (∑ j, Q i j * A k j)*D k := by
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  simp only [flowQ,flowY,mul_add,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [hu,hv,Finset.sum_mul]
  simp only [mul_assoc]
  ring

#print axioms genOp_val
#print axioms contract

end Seed
end
end Landau.Sharp
