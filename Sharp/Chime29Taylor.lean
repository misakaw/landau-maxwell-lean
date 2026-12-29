module
public import Sharp.GradDense28Fourier
public import Mathlib.Analysis.Calculus.Taylor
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

def wave (x s : ℝ) := Complex.exp ((Complex.I*x)*s)
def coeff (n : ℕ) := (n.factorial:ℂ)⁻¹ * Complex.I ^ n
def polyExp (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range (n+1), coeff i * ((x^i : ℝ) : ℂ)

theorem wave_iter (x : ℝ) (n : ℕ) :
    iteratedDeriv n (wave x) = fun s => (Complex.I*x)^n * wave x s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    have h₀ := (((hasDerivAt_id' s).ofReal_comp).const_mul (Complex.I*x)).cexp
    have hh := h₀.const_mul ((Complex.I*x)^n)
    unfold wave
    rw [hh.deriv]
    push_cast
    ring

theorem smooth (x : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (wave x) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem wave_iter_on (x : ℝ) (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    iteratedDerivWithin n (wave x) (Icc 0 1) s = (Complex.I*x)^n * wave x s := by
  have h : ContDiff ℝ n (wave x) := smooth x _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) h.contDiffAt hs,
    wave_iter]

theorem wave_bound (x : ℝ) (n : ℕ) :
    ‖Complex.exp (Complex.I*x) - polyExp n x‖ ≤ |x|^(n+1)/n.factorial := by
  have hd : ContDiffOn ℝ (n+1) (wave x) (Icc 0 1) := (smooth x _).contDiffOn
  have he (s) (hs : s ∈ Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (n+1) (wave x) (Icc 0 1) s‖ ≤ |x|^(n+1) := by
    rw [wave_iter_on x _ hs,norm_mul,wave,Complex.norm_exp]
    simp
  have hh := taylor_mean_remainder_bound hd (right_mem_Icc.mpr zero_le_one) he
  have ht : taylorWithinEval (wave x) n (Icc 0 1) 0 1 = polyExp n x := by
    rw [taylor_within_apply,polyExp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wave_iter_on _ _ (left_mem_Icc.mpr zero_le_one)]
    simp [coeff,Complex.real_smul,wave,mul_pow,mul_assoc]
  rw [ht] at hh
  simpa [wave] using hh

#print axioms wave_bound

end Chime
end
end Landau.Sharp
