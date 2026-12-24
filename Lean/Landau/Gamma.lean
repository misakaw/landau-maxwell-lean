module

public import Landau.Generators

@[expose] public section

/-!
# Local Fisher energy identity

The coefficient vector w is frozen in the spatial derivatives. Its time
derivative is w'. This computation uses differential operators on real
functions, not polynomial placeholders for their derivatives.
-/

namespace Landau.Velocity
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {d : ℕ} {u g : Space d → ℝ}
  (w w' : Channel d → ℝ) (a b : Channel d) (x : Space d)

theorem X_weighted_sum (F : Channel d → Space d → ℝ)
    (hF : ∀ c, ContDiff ℝ ∞ (F c)) :
    X a (fun y => ∑ c, w c * F c y) x = ∑ c, w c * X a (F c) x := by
  rw [X_sum a _ (fun c y => w c*F c y) (fun c _ => contDiff_const.mul (hF c))]
  exact Finset.sum_congr rfl fun c _ => X_scale a (w c) (hF c) x

theorem X_laplace (hu : ContDiff ℝ ∞ u) :
    X a (laplace w u) x = ∑ b, w b * X a (X b (X b u)) x :=
  X_weighted_sum w a x _ fun c => smooth_X c (smooth_X c hu)

theorem X_gamma (hu : ContDiff ℝ ∞ u) :
    X a (gamma w u) x = ∑ b, w b * (2 * (X b u x * X a (X b u) x)) := by
  unfold gamma carré
  rw [X_weighted_sum w a x (fun c y => X c u y * X c u y)
    (fun c => (smooth_X c hu).mul (smooth_X c hu))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [X_mul a (smooth_X c hu) (smooth_X c hu)]
  ring

theorem XX_gamma (hu : ContDiff ℝ ∞ u) :
    X a (X a (gamma w u)) x =
    ∑ b, w b * (2 * ((X a (X b u) x)^2 + X b u x * X a (X a (X b u)) x)) := by
  rw [show X a (gamma w u) = fun y => ∑ b, w b * (2 * (X b u y * X a (X b u) y)) from
    funext fun y => X_gamma w a y hu]
  have ht (c : Channel d) := (smooth_X c hu).mul (smooth_X a (smooth_X c hu))
  rw [X_weighted_sum w a x (fun c y => 2 * (X c u y * X a (X c u) y))
    (fun c => contDiff_const.mul (ht c))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [X_scale a _ (ht c), X_mul a (smooth_X c hu) (smooth_X a (smooth_X c hu))]
  ring

def secondTerm (u : Space d → ℝ) (x : Space d) (a b : Channel d) :=
  (X a (X b u) x)^2 + X b u x * (X a (X a (X b u)) x - X b (X a (X a u)) x)

def gamma2 (w : Channel d → ℝ) (u : Space d → ℝ) (x : Space d) :=
  ∑ a, w a * ∑ b, w b * secondTerm u x a b

theorem laplace_gamma (hu : ContDiff ℝ ∞ u) :
    laplace w (gamma w u) x = 2*gamma2 w u x + 2*carré w u (laplace w u) x := by
  have he : carré w u (laplace w u) x =
      ∑ a, ∑ b, w a * (w b * (X b u x * X b (X a (X a u)) x)) := by
    rw [Finset.sum_comm]
    unfold carré
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [X_laplace w c x hu,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  unfold laplace gamma2
  simp only [XX_gamma w _ x hu, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  unfold secondTerm
  ring

theorem X_exp_mul (hu : ContDiff ℝ ∞ u) (hg : ContDiff ℝ ∞ g) :
    X a (fun y => Real.exp (u y)*g y) x =
    Real.exp (u x)*(X a u x*g x + X a g x) := by
  rw [X_mul a (by fun_prop) hg, X_exp a hu]
  ring

theorem XX_exp_mul (hu : ContDiff ℝ ∞ u) (hg : ContDiff ℝ ∞ g) :
    X a (X a (fun y => Real.exp (u y)*g y)) x =
      Real.exp (u x)*((X a (X a u) x + X a u x * X a u x)*g x +
        2*(X a u x * X a g x) + X a (X a g) x) := by
  rw [show X a (fun y => Real.exp (u y)*g y) =
    fun y => Real.exp (u y)*(X a u y*g y + X a g y) from funext fun y => X_exp_mul a y hu hg]
  rw [X_exp_mul a x hu (((smooth_X a hu).mul hg).add (smooth_X a hg)),
    X_add a ((smooth_X a hu).mul hg) (smooth_X a hg),X_mul a (smooth_X a hu) hg]
  ring

theorem laplace_exp_mul (hu : ContDiff ℝ ∞ u) (hg : ContDiff ℝ ∞ g) :
    laplace w (fun y => Real.exp (u y)*g y) x =
    Real.exp (u x)*((laplace w u x + gamma w u x)*g x +
        2*carré w u g x + laplace w g x) := by
  unfold laplace gamma carré
  simp only [XX_exp_mul _ x hu hg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem euler_gamma (hu : ContDiff ℝ ∞ u) :
    euler (gamma w u) x =
      2*carré w u (euler u) x - 2*gamma (fun a => w a*degree a) u x := by
  have he : euler (gamma w u) x = ∑ b, w b * (2 * (X b u x * euler (X b u) x)) := by
    unfold euler
    change (∑ i, x i * X (.inl i) (gamma w u) x) = _
    simp only [X_gamma w _ x hu, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    change x i * (w c * (2*(X c u x*D i (X c u) x))) = _
    ring
  rw [he]
  unfold gamma carré
  simp only [X_euler _ hu,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def logRate (w : Channel d → ℝ) (u : Space d → ℝ) (x : Space d) :=
  laplace w u x + gamma w u x + d + euler u x

def localEnergy (w : Channel d → ℝ) (u : Space d → ℝ) (x : Space d) :=
  Real.exp (u x) * gamma w u x

def generator (w : Channel d → ℝ) (f : Space d → ℝ) (x : Space d) :=
  laplace w f x + (d:ℝ)*f x + euler f x

def source (w w' : Channel d → ℝ) (u : Space d → ℝ) (x : Space d) :=
  gamma w' u x + 2*gamma (fun a => w a*degree a) u x - 2*gamma2 w u x

def energyRate (w w' : Channel d → ℝ) (u ut : Space d → ℝ) (x : Space d) :=
  Real.exp (u x) * (ut x * gamma w u x + gamma w' u x + 2*carré w u ut x)

@[fun_prop] theorem smooth_logRate (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (logRate w u) := by unfold logRate; fun_prop

@[fun_prop] theorem smooth_localEnergy (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (localEnergy w u) := by unfold localEnergy; fun_prop

theorem logRate_equation (hu : ContDiff ℝ ∞ u) :
    generator w (fun y => Real.exp (u y)) x = Real.exp (u x)*logRate w u x := by
  have hl : laplace w (fun y => Real.exp (u y)) x =
      Real.exp (u x) * (laplace w u x + gamma w u x) := by
    have ht := laplace_exp_mul w x hu (contDiff_const (c := (1:ℝ)))
    have h₀ : carré w u (fun _ => 1) x = 0 := by simp [carré,X_const]
    have h₁ : laplace w (fun _ => 1) x = 0 := by
      unfold laplace
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [show X c (fun _ => 1) = fun _ => 0 from funext (X_const c 1), X_const,mul_zero]
    simpa only [h₀,h₁,mul_one,mul_zero,add_zero] using ht
  unfold generator logRate
  rw [hl,euler_exp hu]
  ring

theorem carré_logRate (hu : ContDiff ℝ ∞ u) :
    carré w u (logRate w u) x = carré w u (laplace w u) x +
      carré w u (gamma w u) x + carré w u (euler u) x := by
  unfold carré
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold logRate
  simp (disch := fun_prop) only [X_add,X_const,add_zero]
  ring

/-- Formula (20), prior to expanding the commutators. -/
theorem local_identity (hu : ContDiff ℝ ∞ u) :
    energyRate w w' u (logRate w u) x =
      generator w (localEnergy w u) x + Real.exp (u x)*source w w' u x := by
  unfold energyRate generator localEnergy source
  rw [carré_logRate w x hu,laplace_exp_mul w x hu (smooth_gamma w hu),
    laplace_gamma w x hu,euler_mul (by fun_prop) (smooth_gamma w hu),
    euler_exp hu,euler_gamma w x hu]
  unfold logRate
  ring

/-- The time chain rule in (20). Only a first time derivative of u and
of each spatial first derivative is needed. -/
theorem hasDerivAt_localEnergy {t : ℝ} (W : ℝ → Channel d → ℝ)
    (U : ℝ → Space d → ℝ) (ut : Space d → ℝ)
    (hW : ∀ c, HasDerivAt (fun s => W s c) (w' c) t)
    (hu : HasDerivAt (fun s => U s x) (ut x) t)
    (hX : ∀ c, HasDerivAt (fun s => X c (U s) x) (X c ut x) t) :
    HasDerivAt (fun s => localEnergy (W s) (U s) x)
      (energyRate (W t) w' (U t) ut x) t := by
  have hG : HasDerivAt (fun s => gamma (W s) (U s) x)
      (gamma w' (U t) x + 2*carré (W t) (U t) ut x) t := by
    have h₀ (c : Channel d) := (hW c).mul ((hX c).mul (hX c))
    have h₁ := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => h₀ c)
    convert h₁ using 1
    · rfl
    simp only [Pi.mul_apply]
    unfold gamma carré
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  convert hu.exp.mul hG using 1
  · rfl
  unfold energyRate
  ring

end
end Landau.Velocity
