module

public import Landau.GaussRatios

@[expose] public section

/-! Pointwise second and fourth moment inequalities for the conditional mean. -/

namespace Landau.Velocity
open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {P F : Space d → ℝ} {s r : ℝ} (x : Space d)

theorem Mean.le_of_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {a b : ℝ} {f g : Ω → ℝ} (h : Mean ν a f) (k : Mean ν b g) (he : ∀ y, f y ≤ g y) :
    a ≤ b := by
  rw [← h.value,← k.value]
  exact integral_mono h.integrable k.integrable he

def noisyPower (P : Space d → ℝ) (s : ℝ) (n : ℕ) (x : Space d) :=
  P x ^ n * gauss s x

theorem PolynomialWeight.noisy (h : PolynomialWeight P) (hs : 0 < s) (n : ℕ) :
    GaussTerm (noisyPower P s n) := h.power n (GaussTerm.normal hs)

theorem mean_noisy (hp : PolynomialWeight P) (hs : 0 < s) (n : ℕ) (r : ℝ) :
    Mean μ (average μ r (noisyPower P s n) x)
      (fun y => P (x-r • y)^n * kernel r s x y) :=
  ⟨(hp.noisy hs n).affine_integrable μ x r,rfl⟩

namespace Conditional

theorem square (h : Conditional μ r s P F) (hp : PolynomialWeight P) (hs : 0 < s) :
    mix μ r s x * F x ^ 2 ≤ average μ r (noisyPower P s 2) x := by
  have hk : Mean μ (mix μ r s x) (kernel r s x) := ⟨integrable_kernel_right x r μ hs,rfl⟩
  have hu := ((h x).scale (2*F x)).sub (hk.scale (F x^2))
  have he : 2*F x*(mix μ r s x * F x) - F x^2*mix μ r s x = mix μ r s x * F x^2 := by ring
  refine (hu.change_value he).le_of_le (mean_noisy x hp hs 2 r) fun y => ?_
  have hl := mul_nonneg (sq_nonneg (P (x-r • y) - F x)) (kernel_pos x y r hs).le
  linarith only [hl]

theorem fourth (h : Conditional μ r s P F) (hp : PolynomialWeight P) (hs : 0 < s) :
    mix μ r s x * F x ^ 4 ≤ average μ r (noisyPower P s 4) x := by
  have hk : Mean μ (mix μ r s x) (kernel r s x) := ⟨integrable_kernel_right x r μ hs,rfl⟩
  have hu := ((h x).scale (4*F x^3)).sub (hk.scale (3*F x^4))
  have he : 4*F x^3*(mix μ r s x * F x) - 3*F x^4*mix μ r s x = mix μ r s x * F x^4 := by ring
  refine (hu.change_value he).le_of_le (mean_noisy x hp hs 4 r) fun y => ?_
  let z := P (x-r • y)
  have hl := mul_nonneg (mul_nonneg (sq_nonneg (z-F x))
    (add_nonneg (sq_nonneg (z+F x)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (sq_nonneg (F x))))) (kernel_pos x y r hs).le
  dsimp only [z] at hl
  linarith only [hl]

end Conditional

theorem average_plus (μ : Measure (Space d)) [IsFiniteMeasure μ] {f g : Space d → ℝ}
    (hf : GaussTerm f) (hg : GaussTerm g) (r : ℝ) :
    average μ r (fun y => f y + g y) x = average μ r f x + average μ r g x :=
  integral_add (hf.affine_integrable μ x r) (hg.affine_integrable μ x r)

theorem average_scale (μ : Measure (Space d)) (f : Space d → ℝ) (r c : ℝ) :
    average μ r (fun y => c*f y) x = c * average μ r f x :=
  integral_const_mul _ _

end
end Landau.Velocity
