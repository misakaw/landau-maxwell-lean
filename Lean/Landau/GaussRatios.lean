module

public import Landau.SourceContinuity

@[expose] public section

/-!
# Derivative-to-density ratios for a Gaussian convolution

Jensen is applied only to first and second Gaussian derivatives divided
by the kernel. Their polynomial moments involve the noise, not the
unsmoothed velocity.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {P Q : Space d → ℝ} {s : ℝ}

/-- A multiplier preserving the class of Gaussian terms. -/
def PolynomialWeight (P : Space d → ℝ) : Prop :=
  ∀ ⦃g : Space d → ℝ⦄, GaussTerm g → GaussTerm (fun x => P x * g x)

namespace PolynomialWeight

theorem const (a : ℝ) : PolynomialWeight (fun _ : Space d => a) := fun ⦃_⦄ hg => hg.scale a

theorem coord (i : Fin d) : PolynomialWeight (fun x : Space d => x i) :=
  fun ⦃_⦄ hg => hg.coord i

theorem mul (h : PolynomialWeight P) (k : PolynomialWeight Q) :
    PolynomialWeight (fun x => P x*Q x) := by
  intro g hg
  simp only [mul_assoc]
  exact h (k hg)

theorem sub (h : PolynomialWeight P) (k : PolynomialWeight Q) :
    PolynomialWeight (fun x => P x-Q x) := by
  intro g hg
  simp only [sub_mul]
  exact (h hg).minus (k hg)

theorem power (h : PolynomialWeight P) (n : ℕ) : PolynomialWeight (fun x => P x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul h

end PolynomialWeight

def normalScore (s : ℝ) (i : Fin d) (z : Space d) := (-s⁻¹)*z i
def normalSecond (s : ℝ) (i j : Fin d) (z : Space d) :=
  normalScore s i z * normalScore s j z - s⁻¹ * (if i = j then 1 else 0 : ℝ)

variable (i j : Fin d)

theorem score_polynomial (s : ℝ) : PolynomialWeight (normalScore s i) :=
  (PolynomialWeight.const _).mul (.coord i)

theorem second_polynomial (s : ℝ) : PolynomialWeight (normalSecond s i j) :=
  ((score_polynomial i s).mul (score_polynomial j s)).sub (.const _)

theorem score_gauss (s : ℝ) (z : Space d) :
    D i (gauss s) z = normalScore s i z * gauss s z := by
  rw [D_gauss]
  unfold normalScore
  ring

theorem second_gauss (s : ℝ) (z : Space d) :
    D i (D j (gauss s)) z = normalSecond s i j z * gauss s z := by
  rw [show D j (gauss s) = fun x => normalScore s j x * gauss s x from funext (score_gauss j s)]
  rw [D_mul i z (by unfold normalScore; fun_prop) (smooth_gauss s),score_gauss i]
  unfold normalSecond normalScore
  rw [D_mul i z contDiff_const (by fun_prop),D_const,D_coord]
  ring

variable (μ : Measure (Space d)) [IsProbabilityMeasure μ] (r : ℝ)

def Conditional (μ : Measure (Space d)) (r s : ℝ) (P F : Space d → ℝ) : Prop :=
  ∀ x, Mean μ (mix μ r s x * F x)
    (fun y => P (x-r • y) * kernel r s x y)

theorem score_conditional (hs : 0 < s) :
    Conditional μ r s (normalScore s i) (D i (logMix μ r s)) := by
  intro x
  have he : D i (logMix μ r s) x = (mix μ r s x)⁻¹*D i (mix μ r s) x :=
    D_log i (smooth_mix _ _ hs) (fun z => (mix_pos _ _ _ hs).ne') x
  rw [he,mul_inv_cancel_left₀ (mix_pos x r μ hs).ne']
  refine (mean_D_kernel x μ r i hs).congr fun y => ?_
  unfold kernel
  rw [D_translate i x _ (smooth_gauss _),score_gauss]

def relativeHess (u : Space d → ℝ) (i j : Fin d) (x : Space d) :=
  D i (D j u) x + D i u x * D j u x

theorem DD_exp {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u) (x : Space d) :
    D i (D j (fun y => Real.exp (u y))) x = Real.exp (u x) * relativeHess u i j x := by
  rw [show D j (fun y => Real.exp (u y)) = fun y => Real.exp (u y)*D j u y from
    funext fun y => D_exp j y hu]
  rw [D_mul i x hu.exp (smooth_D j hu),D_exp i x hu]
  unfold relativeHess
  ring

theorem hess_conditional (hs : 0 < s) :
    Conditional μ r s (normalSecond s i j) (relativeHess (logMix μ r s) i j) := by
  intro x
  have he := DD_exp i j (smooth_logMix μ r hs) x
  simp_rw [exp_logMix μ r hs] at he
  rw [← he]
  refine (mean_DD_kernel x μ r i j hs).congr fun y => ?_
  rw [DD_kernel_left,second_gauss]
  rfl

end
end Landau.Velocity
