module
public import Sharp.Arc28Parameters
public import Sharp.Arc28Finite
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

namespace Bayes

variable {n : ℕ} {w : Fin n → ℝ} {R T : Fin n → Point2 → ℝ} {S : Fin n → Point2 → Point2}

theorem gradient_of_quadratic_bound {F : Point2 → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (hf : Fields.Quadratic F) (hb : ∀ X, |F X| ≤ K*(1+r2 X)^2) (j : Fin 2) (X : Point2) :
    |D j F X| ≤ 9*(K*(1+r2 X)^2) := by
  have ha : 1+r2 (X+e j) ≤ 3*(1+r2 X) := by
    linarith only [r2_triangle X (e j),basis_r2 j,r2_nonneg X]
  have hs : 1+r2 (X-e j) ≤ 3*(1+r2 X) := by
    linarith only [r2_diff X (e j),basis_r2 j,r2_nonneg X]
  have hb' (Y : Point2) (hy : 1+r2 Y ≤ 3*(1+r2 X)) :
      |F Y| ≤ 9*(K*(1+r2 X)^2) := by
    exact (hb Y).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg zero_le_one (r2_nonneg _)) hy 2) hk).trans_eq (by ring))
  rw [hf.deriv,Fields.difference,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((abs_sub _ _).trans ((add_le_add (hb' _ ha) (hb' _ hs)).trans_eq (by ring)))

def majorant (δ C K : ℝ) (X : Point2) :=
  ((Real.sqrt δ)⁻¹ * (((Real.sqrt (Real.pi * 2))⁻¹ ^ 2) * Real.exp C) * (26*K^3)) *
    (1+r2 X)^6 * Real.exp (-(1/(4*C))*r2 X)

theorem majorant_int {δ C K : ℝ} (hd : 0 < δ) (hc : 0 < C) (hk : 0 ≤ K) :
    Integrable (majorant δ C K) := by
  have hf : Continuous (majorant δ C K) := by
    unfold majorant
    have hr : Continuous (r2 (d:=2)) := smooth_r2.continuous
    fun_prop
  apply integrable_of_polynomial_gaussian_bound _ 6 (1/(4*C))
    ((Real.sqrt δ)⁻¹ * (((Real.sqrt (Real.pi * 2))⁻¹ ^ 2) * Real.exp C) * (26*K^3))
    (by positivity) (by positivity) hf.aestronglyMeasurable
  intro X
  rw [Real.norm_eq_abs,majorant,abs_of_nonneg (by positivity)]

#print axioms gradient_of_quadratic_bound
#print axioms majorant_int

end Bayes

end Arc

end
end Landau.Sharp
