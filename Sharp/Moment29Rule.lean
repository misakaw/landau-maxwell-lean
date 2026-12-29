module
public import Sharp.Moment29Algebra
public import Sharp.Recursion29Word
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Moment

open Loom (Row Slots atWord)
open Recursion (Linear)
open scoped BigOperators
variable {ι α β : Type*} {n m : ℕ} {ξ : ℝ}
variable {V : Series ι} {K : ℕ → Integral ι} {a : ℕ → ℝ}
    {f g : Test ι} {P Q : Read ι}

theorem Computes.weight (hf : Computes ξ f P) {c : ℝ → ℝ} (hc : ContinuousAt c ξ) :
    Computes ξ (fun t x => c t*f t x) (fun V => c ξ*P V) := by
  refine ⟨by rw [hf.zero,mul_zero],?_⟩
  intro K V a hk hv ha
  exact ((hc.tendsto.comp ha).mul (hf.limit hk hv ha)).congr
    (fun j => ((hk j).scale (c (a j)) (f (a j))).symm)

theorem Computes.left (hf : Computes ξ f P) (r : ℝ) :
    Computes ξ (fun t x => r*f t x) (fun V => r*P V) :=
  hf.weight (c:=fun _ => r) continuousAt_const

theorem Computes.right (hf : Computes ξ f P) (r : ℝ) :
    Computes ξ (fun t x => f t x*r) (fun V => P V*r) := by
  simp only [mul_comm _ r]
  exact hf.left _

theorem Computes.div (hf : Computes ξ f P) (r : ℝ) :
    Computes ξ (fun t x => f t x/r) (fun V => P V/r) := by
  simp only [div_eq_mul_inv]
  exact hf.right _

theorem Computes.total [Fintype α] {F : ℝ → Row ι → α → ℝ} {U : Series ι → α → ℝ}
    (hf : ∀ i, Computes ξ (fun t x => F t x i) (fun V => U V i)) :
    Computes ξ (fun t x => ∑ i, F t x i) (fun V => ∑ i, U V i) :=
  Computes.sum (F:=fun i t x => F t x i) (U:=fun i V => U V i) _ hf

def prior [Fintype α] (X : α → Row ι) : Integral ι := fun F => 𝔼 s, F (X s)

theorem prior_linear [Fintype α] (X : α → Row ι) : Linear (prior X) := by
  constructor
  · intro f g
    simp only [prior,Pi.add_apply,Finset.expect_add_distrib]
  intro r f
  simp only [prior,Pi.smul_apply,smul_eq_mul,Finset.mul_expect]

#print axioms Computes.weight
#print axioms prior_linear

end Moment
end
end Landau.Sharp
