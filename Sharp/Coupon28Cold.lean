module
public import Sharp.Coupon28Field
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

def missing (k i j : Fin d) := off i j - star k i j

theorem missing_symm (k i j : Fin d) : missing k i j = missing k j i := by
  rw [missing,missing,off_symm,star_symm]

theorem missing_nonneg (k i j : Fin d) : 0 ≤ missing k i j := by
  unfold missing star off
  split_ifs <;> norm_num

theorem both (i j : Fin d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    rot i j (rot i j f) x = crossed i j f x + crossed j i f x := by
  unfold crossed rot
  rw [D_sub j x (f:=fun y => y i * D j f y) (g:=fun y => y j * D i f y)
        (by fun_prop) (by fun_prop),
      D_sub i x (f:=fun y => y i * D j f y) (g:=fun y => y j * D i f y)
        (by fun_prop) (by fun_prop)]
  ring

theorem defect (hd : 2 ≤ d) (k : Fin d) (M : Space d)
    (hf : ContDiff ℝ ∞ f) (x : Space d) (c : ℝ) :
    2*c*(Velocity.backward M f x - part (star k) M f x) =
      (1/order d)*∑ i, ∑ j, missing k i j * (c * rot i j (rot i j f) x) := by
  have hh (i j : Fin d) : missing k i j * (c * rot i j (rot i j f) x) =
      c*(missing k i j*crossed i j f x) + c*(missing k j i*crossed j i f x) := by
    rw [both _ _ hf,missing_symm k j i]
    ring
  rw [star_defect hd _ _ hf]
  simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i j => missing k j i*crossed j i f x)]
  unfold missing
  ring

variable {k : Fin d} {p M : Space d}

def Level (k : Fin d) (p : Space d) := ∀ i j, i ≠ k → j ≠ k → p i = p j

theorem lower (hp : ∀ i, 0 < p i) (he : Level k p) (c : ℝ) (hf : ContDiff ℝ ∞ f)
    (x : Space d) (i j : Fin d) :
    missing k i j*dirichlet p (rot i j f) x ≤ face (star k) p c f x i j := by
  have hn := face_nonneg hp (star k) c f x i j
  by_cases h : i=k ∨ j=k
  · simpa only [missing,star,ite_eq_left h,sub_self,zero_mul] using hn
  by_cases hij : i=j
  · subst j
    simpa only [missing,star_diag,off_diag,sub_self,zero_mul] using hn
  have hh := not_or.mp h
  have h₁ : star k i j = 0 := ite_eq_right h
  have h₂ : star k j i = 0 := (star_symm k j i).trans h₁
  rw [face_eq hp (he i j hh.1 hh.2) h₁ h₂ _ hf,missing,h₁,off,
    ite_eq_right hij,sub_zero,one_mul]

#print axioms defect
#print axioms lower

end Turn

end Dual

end
end Landau.Sharp
