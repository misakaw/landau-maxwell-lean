module
public import Sharp.Mask28Base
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

def crossed (i j : Fin d) (f : Scalar d) (x : Space d) :=
  rot i j (fun v => v i * D j f v) x

theorem crossed_eq (hf : ContDiff ℝ ∞ f) (h : i ≠ j) (x : Space d) :
    crossed i j f x = x i * rot i j (D j f) x - x j * D j f x := by
  unfold crossed rot
  rw [D_mul i x (f:=fun v => v i) (by fun_prop) (smooth_D j hf),
      D_mul j x (f:=fun v => v i) (by fun_prop) (smooth_D j hf),
      D_coord,D_coord,ite_eq_left rfl,ite_eq_right (Ne.symm h)]
  ring

theorem part_cross {L : Fin d → Space d} (hL : ∀ i, L i i = 0) (hs : ∀ i j, L i j = L j i)
    (M : Space d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    part L M f x = heat M f x - Velocity.euler f x +
      (1/order d)*∑ i, ∑ j, L i j*crossed i j f x := by
  have he (i j : Fin d) :
      L i j*crossed i j f x =
      L i j * (x i * rot i j (D j f) x) - L j i * (x j * D j f x) := by
    by_cases h : i=j
    · subst j; simp [hL]
    rw [crossed_eq hf h,hs j i,mul_sub]
  have hg (i : Fin d) :
      (1/order d)*x i*(∑ j, L i j*rot i j (D j f) x) - drift L i*x i*D i f x =
      (1/order d)*(∑ j, L i j * (x i * rot i j (D j f) x)) -
      x i * D i f x - (1/order d)*(∑ j, L i j * (x i * D i f x)) := by
    simp only [drift,mul_left_comm (L i _) (x i),← Finset.mul_sum,← Finset.sum_mul]
    ring
  unfold part Velocity.euler
  simp only [he,hg,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i j => L j i * (x j*D j f x))]
  ring

theorem star_defect (hd : 2 ≤ d) (k : Fin d) (M : Space d) (hf : ContDiff ℝ ∞ f)
    (x : Space d) :
    Velocity.backward M f x - part (star k) M f x =
      (1/order d)*∑ i, ∑ j, (off i j-star k i j)*crossed i j f x := by
  rw [← part_off hd M hf,part_cross off_diag off_symm M hf,
    part_cross (star_diag _) (star_symm _) M hf]
  simp only [sub_mul,Finset.sum_sub_distrib]
  ring

#print axioms star_defect

end Dual

end
end Landau.Sharp
