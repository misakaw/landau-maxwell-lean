module
public import Sharp.March29Converge
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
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
/-- An affine recursion is represented homogeneously by including one
fixed coordinate. Powers are indexed by ordered words, with repetitions
allowed. This avoids a choice of polynomial basis. -/
abbrev Row (ι : Type*) := ι → ℝ
abbrev Table (ι : Type*) := ι → Row ι
abbrev Slots (ι : Type*) (n : ℕ) := Fin n → ι

def atWord (n : ℕ) (x : Row ι) (a : Slots ι n) : ℝ :=
  ∏ i, x (a i)

def power (n : ℕ) (A : Table ι) (a b : Slots ι n) : ℝ :=
  ∏ i, A (a i) (b i)

def applyTo (A : Table ι) (x : Row ι) (a : ι) : ℝ := ∑ b, A a b*x b

theorem atWord_apply (n : ℕ) (A : Table ι) (x : Row ι) :
    atWord n (applyTo A x) = applyTo (power n A) (atWord n x) := by
  classical
  funext a
  change (∏ i, ∑ j, A (a i) j*x j) = _
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => ι) (fun i j => A (a i) j*x j)]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

variable [DecidableEq ι]

def eye (i j : ι) := if i = j then (1:ℝ) else 0

theorem eye_apply (x : Row ι) : applyTo eye x = x := by
  funext i
  simp [applyTo,eye]

omit [Fintype ι] in
theorem power_eye (n : ℕ) : power n (eye (ι:=ι)) = eye := by
  funext a b
  by_cases h : a = b
  · subst b
    simp [eye,power]
  have hn : ∃ i, a i ≠ b i := by
    by_contra! he
    exact h (funext he)
  obtain ⟨i,hi⟩ := hn
  rw [eye,ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (show eye (a i) (b i) = 0 from
    ite_eq_right hi)

#print axioms atWord_apply
#print axioms power_eye

end Loom
end
end Landau.Sharp
