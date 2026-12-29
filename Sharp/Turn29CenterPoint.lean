module
public import Sharp.Turn29CenterMotion
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

theorem factor_pos (hd : 2 ≤ d) (z x : Space d) (i j : Fin d) :
    0 ≤ factor z x i j := by
  have hq : 0 ≤ order d - 1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    unfold order
    linarith
  unfold factor
  positivity

theorem area_pos (f : Scalar d) (x : Space d) : 0 ≤ area f x :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

theorem young {U V C y : ℝ} (h₁ : 0 ≤ U) (h₂ : 0 ≤ V)
    (h : y^2 ≤ U*V) (hc : C ∈ Icc (0:ℝ) 1) (r : ℝ) :
    4*r*C*y ≤ V + 4*r^2*U := by
  have hh : C^2*y^2 ≤ U*V := by
    exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hc.1,hc.2] : C^2 ≤ 1)).trans h
  by_contra! hh'
  have hw : (V + 4*r^2*U)^2 < (4*r*C*y)^2 :=
    (sq_lt_sq₀ (by positivity) (by linarith [show 0 ≤ V + 4*r^2*U by positivity])).mpr hh'
  linarith only [hw,sq_nonneg (V-4*r^2*U),mul_le_mul_of_nonneg_left hh (sq_nonneg r)]

def contrast (M : Space d) (i j : Fin d) := (2*(M i-M j))^2/(2*M i)

theorem direct (hd : 2 ≤ d) (hm : ∀ a, 0 < M a) (ht : 0 ≤ t)
    (i j : Fin d) (z L x : Space d) (r : ℝ) (f : Scalar d)
    (hy : (z i*axis f x j-z j*axis f x i)^2 ≤ factor z x i j * area f x) :
    0 ≤ slopeAt M L z i j r t f x +
      r^2*(contrast M i j + 4*(1/order d)*factor z x i j) := by
  have he := young (factor_pos hd z x i j) (area_pos f x) hy
    (show Real.exp (-2*t) ∈ Icc (0:ℝ) 1 from
      ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩) r
  have hu := mul_le_mul_of_nonneg_left he (one_div_pos.mpr (order_pos hd)).le
  have hb := heat_one (fun a => (hm a).le) i j f x
  have hH := heat_square (g:=D i (D j f) x) (a:=2*r*(M i-M j)) (hm i) zero_lt_one
  have hk := coercive hd M f x (shifted L f x)
  unfold slopeAt contrast forcing
  linear_combination hu + hk + 2*hb + hH

#print axioms direct

end Center
end Turn
end Dual
end
end Landau.Sharp
