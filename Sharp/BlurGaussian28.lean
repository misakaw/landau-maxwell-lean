module
public import Sharp.LinearPoint28
public import Sharp.ShiftIso28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}


theorem complete (hs : 0 < s) (ht : 0 < t) (a x y z : ℝ) :
    -((z-y)^2)/(2*s) + -((x-a*z)^2)/(2*t) =
    -((x-a*y)^2)/(2*(t+a^2*s)) +
      -((z-((t*y + a*s*x)/(t+a^2*s)))^2)/(2*(s*t/(t+a^2*s))) := by
  have : 0 < t+a^2*s := by positivity
  field_simp
  ring

def center (s t a : ℝ) (x y : Space d) : Space d :=
  fun i => (t*y i + a*s*x i)/(t+a^2*s)

theorem exponent (hs : 0 < s) (ht : 0 < t) (a : ℝ) (x y z : Space d) :
    -(r2 (z-y))/(2*s) + -(r2 (x-a • z))/(2*t) =
      -(r2 (x-a • y))/(2*(t+a^2*s)) +
        -(r2 (z-center s t a x y))/(2*(s*t/(t+a^2*s))) := by
  simp only [r2,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_neg_distrib,
    Finset.sum_div,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => complete hs ht a _ _ _

theorem prefactor (d : ℕ) (hs : 0 < s) (ht : 0 < t) (a : ℝ) :
    (Real.sqrt (Real.pi*(2*s)))⁻¹^d * (Real.sqrt (Real.pi*(2*t)))⁻¹^d =
    (Real.sqrt (Real.pi*(2*(t+a^2*s))))⁻¹^d *
      (Real.sqrt (Real.pi*(2*(s*t/(t+a^2*s)))))⁻¹^d := by
  have : 0 < t+a^2*s := by positivity
  rw [← mul_pow,← mul_pow,← mul_inv,← mul_inv,← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 3
  field_simp

theorem product (hs : 0 < s) (ht : 0 < t) (a : ℝ) (x y z : Space d) :
    kernel 1 s z y * kernel a t x z =
      kernel a (t+a^2*s) x y * gauss (s*t/(t+a^2*s)) (z-center s t a x y) := by
  simp only [kernel,one_smul,gauss]
  rw [mul_mul_mul_comm,← Real.exp_add,exponent hs ht,prefactor d hs ht a,Real.exp_add]
  ring

theorem kernel_comp (hs : 0 < s) (ht : 0 < t) (a : ℝ) (x y : Space d) :
    (∫ z, kernel 1 s z y * kernel a t x z) = kernel a (t+a^2*s) x y := by
  simp_rw [product hs ht]
  rw [integral_const_mul,integral_sub_right_eq_self,integral_gauss _ (by positivity),mul_one]

#print axioms kernel_comp

end Blur

end
end Landau.Sharp
