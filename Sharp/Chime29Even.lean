module
public import Sharp.Chime29Taylor
public import Sharp.Energy28Core
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}

open HighLaw28 (phase)
variable {μ : Measure (Space d)} {ρ : ℕ → Measure (Space d)} {n m : ℕ} {k : Space d}
open Landau.Sharp.Dual

def orderAt (n : ℕ) := 2*n+1

def bound (n : ℕ) (x : ℝ) := x^(orderAt n+1) / (orderAt n).factorial

theorem order_tendsto : Tendsto orderAt atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ orderAt n by unfold orderAt; omega) tendsto_id

theorem even_pow (x : ℝ) (n : ℕ) :
    |x|^(orderAt n+1) = x^(orderAt n+1) := by
  rw [show orderAt n+1 = 2*(n+1) by unfold orderAt;omega,pow_mul,pow_mul,sq_abs]

theorem bound_eq (n : ℕ) (x : ℝ) :
    bound n x = |x| * (|x|^(orderAt n)/(orderAt n).factorial) := by
  rw [bound,← even_pow,pow_succ',mul_div_assoc]

theorem bound_point (n : ℕ) (x : ℝ) :
    ‖Complex.exp (Complex.I*x) - polyExp (orderAt n) x‖ ≤ bound n x := by
  simpa only [even_pow,bound] using wave_bound x (orderAt n)

theorem bound_tendsto (x : ℝ) : Tendsto (fun n => bound n x) atTop (𝓝 0) := by
  have h := (Real.summable_pow_div_factorial |x|).tendsto_atTop_zero.comp order_tendsto
  simpa only [bound_eq,Function.comp_def,mul_zero] using h.const_mul |x|

theorem bound_exp (n : ℕ) (x : ℝ) : bound n x ≤ Real.exp (2*|x|) := by
  have ht : |x| ≤ Real.exp |x| :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [bound_eq,two_mul,Real.exp_add]
  exact mul_le_mul ht (Real.pow_div_factorial_le_exp _ (abs_nonneg _) _) (by positivity)
    (Real.exp_pos _).le

theorem remainder_zero (h : Tails μ) (k : Space d) :
    Tendsto (fun n => ∫ x, bound n (phase k x) ∂μ) atTop (𝓝 0) := by
  let c : ℝ := 2*(∑ i, |k i|)
  have hd (n : ℕ) : Integrable (fun x => bound n (phase k x)) μ :=
    (h.poly ((GradDense28.phase_poly k).pow (orderAt n+1))).div_const _
  rw [← integral_zero (μ:=μ) (G:=ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun x => Real.exp (c*‖x‖))
    (fun n => (hd n).aestronglyMeasurable) (h.exp c)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => bound_tendsto (phase k x))
  have hn : 0 ≤ bound n (phase k x) := by rw [bound_eq]; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact (bound_exp _ _).trans (Real.exp_le_exp.mpr
    (by unfold c; linarith only [GradDense28.phase_abs_le k x]))

#print axioms bound_point
#print axioms remainder_zero

end Chime
end
end Landau.Sharp
