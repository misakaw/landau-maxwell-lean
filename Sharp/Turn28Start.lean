module
public import Sharp.Turn28Path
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

namespace Turn

variable {A : Scheme d} {T : ℝ} {K : ℝ → ℝ} {p : Space d}

def input (p : Space d) (i j : Fin d) (x : Space d) := p i*(x j)^2 + p j*(x i)^2

def gap (A : Scheme d) (i j : Fin d) (t : ℝ) :=
  A.p t j * (2*(A.M t i-A.M t j))^2/(2*A.M t i)

def control (A : Scheme d) (ν : Curve d) (i j : Fin d) (K : ℝ → ℝ)
    (r t : ℝ) (f : Scalar d) :=
  r^2*K t + ∫ x, test (A.p t) i j r f x ∂ν t

theorem initial_cost (hp : ∀ i, 0 < p i) (hne : i ≠ j) (x : Space d) (f : Scalar d) (r : ℝ) :
    0 ≤ r^2 * input p i j x + test p i j r f x := by
  let F := fun k => (1/p k)*(D k f x)^2
  have hw (k : Fin d) : 0 ≤ F k :=
    mul_nonneg (one_div_pos.mpr (hp k)).le (sq_nonneg _)
  have he : F i + F j ≤ ∑ k, F k := by
    rw [← Finset.add_sum_erase _ F (Finset.mem_univ i)]
    exact add_le_add le_rfl (Finset.single_le_sum (f:=F)
      (fun k _ => hw k) (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩))
  change (1/p i)*(D i f x)^2 + (1/p j)*(D j f x)^2 ≤ dirichlet p f x at he
  unfold input test rot
  linear_combination he + spin_square (k:= -r*x j) (g:=D i f x) (hp i) +
    spin_square (k:=r*x i) (g:=D j f x) (hp j)

structure Account (A : Scheme d) (ν : Curve d) (i j : Fin d) (T : ℝ) (K : ℝ → ℝ) :
    Prop where
  initial : (∫ x, input (A.p 0) i j x ∂ν 0) ≤ K 0
  cont : ContinuousOn K (Icc 0 T)
  rate : ∀ s ∈ Ioo 0 T, ∃ v, HasDerivAt K v s ∧ gap A i j s ≤ v

theorem start (h : A.Valid T) (ht : 0 ≤ T) (hl : Law A.M ν) (hne : i ≠ j)
    (hc : Account A ν i j T K) (r : ℝ) (hf : Poly n f) :
    0 ≤ control A ν i j K r 0 f := by
  have hp := h.weights 0 ⟨le_rfl,ht⟩
  let p := A.p 0
  have hi : Poly 2 (input p i j) :=
    (((Poly.variable j).pow 2).smul (p i)).add (((Poly.variable i).pow 2).smul (p j))
  have hh : Poly (n*2) (dirichlet p f) :=
    Poly.sum (F:=fun k v => (1/p k)*(D k f v)^2) Finset.univ fun k _ =>
      (((hf.dx k).pow 2).smul _)
  have hb : Poly (n*2) (test p i j r f) :=
    hh.sub (((hf.spin i j).smul (2*r)).mono (by omega))
  have ht' : 0 ≤ ∫ x, r^2 * input p i j x + test p i j r f x ∂ν 0 :=
    integral_nonneg (fun x => initial_cost hp hne x f r)
  rw [integral_add ((hl.integrable hi 0 le_rfl).const_mul _)
    (hl.integrable hb 0 le_rfl),integral_const_mul] at ht'
  exact ht'.trans (add_le_add (mul_le_mul_of_nonneg_left hc.initial (sq_nonneg r)) le_rfl)

#print axioms start

end Turn

end Dual

end
end Landau.Sharp
