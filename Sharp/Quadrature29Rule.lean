module
public import Sharp.Seed29Wick
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quadrature
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix BigOperators
variable {n m : ℕ} {p q : Space d → ℝ} {U : Readout d}
    {x y : Space d} {k i j : Fin d}

/-- A finite integration formula on one degree filtration. Its weights
are real and may have either sign. -/
structure Rule (d : ℕ) where
  nodes : Finset (Space d)
  weight : ↥nodes → ℝ

def Exact (R : Rule d) (U : Readout d) (n : ℕ) : Prop :=
  ∀ ⦃p⦄, Poly n p → (∑ x : ↥R.nodes, R.weight x*p x) = U.eval p

def point (d n : ℕ) (x : Space d) := (Seed.atom x).lin n

theorem exists_exact (U : Readout d) (n : ℕ) : ∃ R, Exact R U n := by
  have hi : (⨅ x, LinearMap.ker (point d n x)) ≤ LinearMap.ker (U.lin n) := by
    intro p hp
    have h : p = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hp x)
    rw [h]
    exact Submodule.zero_mem _
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hi)
  let R : Rule d := ⟨w.support,fun i => w i⟩
  refine ⟨R,?_⟩
  intro p hp
  let v : Trial d n := ⟨p,hp⟩
  have he := LinearMap.congr_fun hw v
  simp only [Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at he
  change (∑ i : ↥w.support, w i * p i) = _
  rw [Finset.sum_coe_sort w.support (fun i => w i*p i)]
  exact he

variable {R : Rule d}

theorem Exact.apply (h : Exact R U n) (hm : m ≤ n) (hp : Poly m p) :
    (∑ x : ↥R.nodes, R.weight x*p x) = U.eval p :=
  h (hp.mono hm)

theorem Exact.mass (h : Exact R U n) (hw : U.eval (fun _ => 1) = 1) :
    ∑ x, R.weight x = 1 := by
  simpa only [mul_one,hw] using h (Poly.const n 1)

#print axioms exists_exact
#print axioms Exact.mass

end Quadrature
end
end Landau.Sharp
