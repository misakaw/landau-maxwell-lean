module
public import Sharp.Lagoon30Edge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Lagoon
variable {d : ℕ}

variable {j t : ℝ} {E F : ℝ → ℝ}

/-- The error equation is applied to the two numerators, so its
coefficients stay regular at the left endpoint. -/
def weight (j s : ℝ) := 1-(1-j)*s
def first (j : ℝ) := (2-3*j)*(-j*(1-2*j)/6)
def second (j : ℝ) := (2-6*j)*((9*j-2)*j/4)

structure System (j : ℝ) (E F : ℝ → ℝ) : Prop where
  initE : E 0 = 0
  initF : F 0 = 0
  diffE : ∀ s ∈ Icc (0:ℝ) (103/1000), DifferentiableAt ℝ E s
  diffF : ∀ s ∈ Icc (0:ℝ) (103/1000), DifferentiableAt ℝ F s
  eqE : ∀ s ∈ Ioc (0:ℝ) (103/1000),
    weight j s * deriv E s + E s = first j * s^3
  eqF : ∀ s ∈ Ioc (0:ℝ) (103/1000),
    weight j s * deriv F s + 2*(1+j)*F s = 2*E s + second j * s^4

theorem base (hj : j ∈ Icc (0:ℝ) (1/3)) (ht : t ∈ Ioc (0:ℝ) (103/1000)) :
    897/1000 ≤ weight j t := by
  unfold weight
  linarith only [mul_nonneg hj.1 ht.1.le,ht.2]

theorem first_bound (hj : j ∈ Icc (0:ℝ) (1/3)) : |first j| ≤ 1/24 := by
  have hp : 0 ≤ 2-3*j := by linarith [hj.2]
  have hs : 0 ≤ 1-2*j := by linarith [hj.2]
  have ha : j*(1-2*j) ≤ 1/8 := by nlinarith [sq_nonneg (j-1/4)]
  rw [first,abs_mul,abs_div,abs_mul,abs_neg,abs_of_nonneg hp,abs_of_nonneg hj.1,
    abs_of_nonneg hs,abs_of_pos (by norm_num : (0:ℝ)<6)]
  exact (mul_le_mul (by linarith only [hj.1] : 2-3*j ≤ 2)
    (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 6))
    (div_nonneg (mul_nonneg hj.1 hs) (by norm_num)) (by norm_num)).trans_eq (by norm_num)

theorem second_bound (hj : j ∈ Icc (0:ℝ) (1/3)) : |second j| ≤ 1/12 := by
  have hp : 0 ≤ j*(1-3*j) := mul_nonneg hj.1 (by linarith [hj.2])
  have ha : j*(1-3*j) ≤ 1/12 := by nlinarith [sq_nonneg (j-1/6)]
  have hb : |9*j-2| ≤ 2 := abs_le.mpr ⟨by linarith [hj.1],by linarith [hj.2]⟩
  rw [show second j = j*(1-3*j)*(9*j-2)/2 by unfold second; ring,
    abs_div,abs_mul,abs_of_nonneg hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right (mul_le_mul ha hb (abs_nonneg _) (by norm_num))
    zero_le_two).trans_eq (by norm_num)

#print axioms first_bound
#print axioms second_bound

end Lagoon
end
end Landau.Sharp
