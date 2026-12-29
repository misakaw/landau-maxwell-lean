module
public import Sharp.Recursion29Linear
public import Sharp.Hinge29Sym
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Flex (Mat)
open Roll (Sign)
open Hinge (Fixed pull)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F G : Space d → ℝ}
theorem Linear.centered (hf : Linear F) (k : Fin d) (O : Mat d) :
    (𝔼 σ, F (pull k O σ)) = 0 := by
  have he (σ : Sign d) := hf.expand (pull k O σ)
  simp only [he,Finset.expect_sum_comm,← Finset.mul_expect,Hinge.centered,
    mul_zero,Finset.sum_const_zero]

/-- Invariance of an average under rotating the sign innovations.
No invariance of the full discrete distribution is needed. -/
def Stable (k : Fin d) (F : Space d → ℝ) :=
  ∀ ⦃O : Mat d⦄, Fixed k O →
    (𝔼 σ, F (pull k O σ)) = 𝔼 σ, F (Roll.unit k σ)

theorem Stable.const (k : Fin d) (c : ℝ) : Stable k (fun _ => c) :=
  fun _ _ => rfl

theorem Stable.plus (hf : Stable k F) (hg : Stable k G) :
    Stable k (fun x => F x+G x) := by
  intro O ho
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,hf ho,hg ho]

theorem Stable.left (hf : Stable k F) (c : ℝ) : Stable k (fun x => c*F x) := by
  intro O ho
  rw [← Finset.mul_expect,← Finset.mul_expect,hf ho]

theorem Stable.right (hf : Stable k F) (c : ℝ) : Stable k (fun x => F x*c) := by
  simpa only [mul_comm c] using hf.left c

theorem Stable.sum [Fintype α] {h : Space d → α → ℝ}
    (hh : ∀ i, Stable k (fun x => h x i)) :
    Stable k (fun x => ∑ i, h x i) := by
  intro O ho
  rw [Finset.expect_sum_comm,Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun i _ => hh i ho

theorem Linear.pair (hd : 2 ≤ d) (hf : Linear F) (hg : Linear G) (k : Fin d) :
    Stable k (fun u => F u * G u) := by
  intro O ho
  have hx (u : Space d) :
      F u * G u = ∑ i, ∑ j, (F (basis i)*G (basis j)) * (u i*u j) := by
    rw [hf.expand u,hg.expand u,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hx,Finset.expect_sum_comm,← Finset.mul_expect,Hinge.squareLaw hd ho]

#print axioms Linear.centered
#print axioms Linear.pair

end Recursion
end
end Landau.Sharp
