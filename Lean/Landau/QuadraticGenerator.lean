module

public import Landau.MeasureRegularity

@[expose] public section

/-! The forward generator, linearity and its quadratic chain rule. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {f : Space d → ℝ} {C L p B : ℝ}

variable {g : Space d → ℝ} (w : Channel d → ℝ) (x : Space d)

theorem X_subtract (c : Channel d) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    X c (fun y => f y - g y) x = X c f x - X c g x := by
  rcases c with i|⟨i,j⟩
  · exact D_sub i x hf hg
  · change rot i j _ x = rot i j f x - rot i j g x
    simp only [rot,D_sub _ x hf hg]
    ring

theorem generator_subtract (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    generator w (fun y => f y - g y) x = generator w f x - generator w g x := by
  have hh (c : Channel d) : X c (fun y => f y - g y) = fun y => X c f y - X c g y :=
    funext fun y => X_subtract y c hf hg
  unfold generator laplace euler
  simp only [hh,X_subtract x _ (smooth_X _ hf) (smooth_X _ hg),D_sub _ x hf hg,
    mul_sub,Finset.sum_sub_distrib]
  ring

theorem generator_const_mul (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    generator w (fun y => c * f y) x = c * generator w f x := by
  have hh (a : Channel d) : X a (fun y => c * f y) = fun y => c * X a f y :=
    funext fun y => X_scale a c hf y
  have hl : laplace w (fun y => c * f y) x = c * laplace w f x := by
    rw [laplace,laplace,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hh,X_scale _ _ (smooth_X _ hf)]; ring
  have he : euler (fun y => c * f y) x = c * euler f x := by
    rw [euler,euler,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [D_mul _ _ contDiff_const hf,D_const]; ring
  rw [generator,generator,hl,he]
  ring

theorem double_square (c : Channel d) (hf : ContDiff ℝ ∞ f) :
    X c (X c (fun y => f y * f y)) x =
      2 * (X c f x * X c f x) + 2*f x * X c (X c f) x := by
  have hh : X c (fun y => f y * f y) = fun y => X c f y * f y + f y * X c f y :=
    funext fun y => X_mul c hf hf y
  rw [hh,X_add _ ((smooth_X c hf).mul hf) (hf.mul (smooth_X c hf)),
    X_mul _ (smooth_X c hf) hf,X_mul _ hf (smooth_X c hf)]
  ring

theorem generator_square (hf : ContDiff ℝ ∞ f) :
    generator w (fun y => f y * f y) x =
    2 * f x * generator w f x - d*(f x * f x) + 2*gamma w f x := by
  have hl : laplace w (fun y => f y * f y) x =
      2*f x*laplace w f x + 2*gamma w f x := by
    unfold laplace gamma carré
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [double_square x a hf]; ring
  rw [generator,generator,hl,euler_mul hf hf]
  ring

theorem generator_ineq (hf : ContDiff ℝ ∞ f) (hw : ∀ a, 0 ≤ w a) (c : ℝ) (hc : 0 ≤ c) :
    c * (2*f x * generator w f x - d*(f x * f x)) ≤
    generator w (fun y => c * (f y * f y)) x := by
  rw [generator_const_mul _ _ (hf.mul hf),generator_square w x hf]
  have hg : 0 ≤ gamma w f x := Finset.sum_nonneg fun a _ =>
    mul_nonneg (hw a) (mul_self_nonneg _)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc

end
end Landau.Velocity
