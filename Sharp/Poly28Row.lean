module
public import Sharp.Poly28Form
public import Sharp.Poly28Spin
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

def others (p : Space d) (i : Fin d) := (∑ j, p j)-p i
def drift (L : Fin d → Space d) (i : Fin d) := 1+(1/order d)*∑ j, L i j
def row (L : Fin d → Space d) (p : Space d) (i : Fin d) := ∑ j, p j * L i j
def rowSq (L : Fin d → Space d) (p : Space d) (i : Fin d) := ∑ j, p j * (L i j)^2

def force (L : Fin d → Space d) (p : Space d) (c : ℝ) (i : Fin d) :=
  c*((1/order d)*row L p i - p i*drift L i)

def slope (p : Space d) (i : Fin d) :=
  2 * (1/order d) * (1/p i)^2 * others p i - 4*(1/p i)

/-- Young's inequality for all pairs issuing from one coordinate,
keeping the off-diagonal sum in the quadratic term. -/
theorem row_square {p z : Space d} {L : Fin d → Space d}
    (hp : ∀ j, 0 < p j) (hl : L i i = 0) (hz : z i = 0)
    (m n : ℝ) :
    2*m*(∑ j, z j) + 2*n*(∑ j, L i j*z j) ≤ (∑ j, (1/p j)*(z j)^2) +
      (m^2*others p i + 2*m*n*row L p i + n^2*rowSq L p i) := by
  have aux (j : Fin d) :
      2*m*z j + 2*n*(L i j*z j) ≤ (1/p j)*(z j)^2 +
        (m^2 * (p j - (if i=j then p j else 0)) +
          2*m*n*(p j * L i j) + n^2*(p j * (L i j)^2)) := by
    by_cases h : i=j
    · subst j
      simp [hz,hl]
    rw [ite_eq_right h,sub_zero]
    convert spin_square (k:=m+n*L i j) (g:=z j) (hp j) using 1 <;> ring
  have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => aux j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
  exact h

theorem row_bound (hd : 2 ≤ d) {p z : Space d} {L : Fin d → Space d}
    (hp : ∀ j, 0 < p j) (hl : L i i = 0) (hz : z i = 0)
    (g x c : ℝ) :
    2*c*((1/order d)*x*(∑ j, L i j*z j) - drift L i*x*g) ≤
      slope p i*g^2 + 2*(1/p i)*g*
        (2*g-2*(1/order d)*(∑ j, z j)+force L p c i*x) +
        2*(1/order d)*(∑ j, (1/p j)*(z j)^2) +
        (1/order d)*c^2/2*rowSq L p i*x^2 := by
  have hq := order_pos hd
  have ha := mul_le_mul_of_nonneg_left (row_square hp hl hz ((1/p i)*g) (c*x/2))
    (show 0 ≤ 2*(1/order d) by positivity)
  have he : (1/p i)*p i = 1 := one_div_mul_cancel (hp i).ne'
  unfold slope force
  linear_combination ha + (2*c*drift L i*x*g)*he

#print axioms row_square
#print axioms row_bound

end Dual

end
end Landau.Sharp
