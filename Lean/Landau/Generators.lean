module

public import Landau.Casimir
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

@[expose] public section

/-! Finite weighted sums of Cartesian and rotational vector fields. -/

namespace Landau.Velocity
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {f g : Space d → ℝ}

def euler (f : Space d → ℝ) (x : Space d) := ∑ k, x k * D k f x

@[fun_prop] theorem smooth_euler (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (euler f) := by
  unfold euler
  fun_prop

theorem euler_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space d) :
    euler (fun y => f y*g y) x = euler f x*g x + f x*euler g x := by
  unfold euler
  rw [Finset.sum_mul, Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_mul i x hf hg]
  ring

theorem euler_exp (hf : ContDiff ℝ ∞ f) (x : Space d) :
    euler (fun y => Real.exp (f y)) x = Real.exp (f x)*euler f x := by
  unfold euler
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_exp i x hf]
  ring

theorem D_euler (i : Fin d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    D i (euler f) x = euler (D i f) x + D i f x := by
  unfold euler
  rw [D_sum i x _ (fun k (y : Space d) => y k * D k f y) (by intros; fun_prop)]
  simp (disch := fun_prop) only [D_mul, D_coord, D_comm i _ x hf, Finset.sum_add_distrib]
  simp [add_comm]

theorem rot_euler (i j : Fin d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    rot i j (euler f) x = euler (rot i j f) x := by
  change x i*D j (euler f) x - x j*D i (euler f) x = _
  rw [D_euler j hf,D_euler i hf]
  unfold euler
  simp only [D_rot i j _ x hf,rot, mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [← mul_assoc,← Finset.sum_mul]
  simp only [mul_ite,mul_zero,mul_one,Finset.sum_ite_eq', Finset.mem_univ,ite_true]
  simp only [Finset.mul_sum]
  have h (i j : Fin d) :
      (∑ k, x k * x i * D j (D k f) x) = ∑ k, x i * (x k * D k (D j f) x) :=
    Finset.sum_congr rfl fun k _ => by rw [D_comm j k x hf]; ring
  rw [h,h]
  ring

abbrev Channel (d : ℕ) := Fin d ⊕ (Fin d × Fin d)
def direction : Channel d → Direction d
  | .inl i => .shift i
  | .inr (i,j) => .spin i j
abbrev X (a : Channel d) := (direction a).act
def degree : Channel d → ℝ
  | .inl _ => 1
  | .inr _ => 0

theorem X_sum (a : Channel d) {ι : Type*} (s : Finset ι) (F : ι → Space d → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (x : Space d) :
    X a (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, X a (F i) x := by
  rcases a with i|⟨i,j⟩
  · exact D_sum i x s F hF
  · simp only [X,direction,Direction.act,rot,D_sum _ x s F hF,Finset.mul_sum,
      Finset.sum_sub_distrib]

theorem X_const (a : Channel d) (c : ℝ) (x : Space d) : X a (fun _ => c) x = 0 := by
  rcases a with i|⟨i,j⟩ <;> simp [X,direction,Direction.act,rot,D_const]

theorem X_add (a : Channel d) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space d) :
    X a (fun y => f y+g y) x = X a f x + X a g x := by
  rcases a with i|⟨i,j⟩
  · exact D_add i x hf hg
  · exact rot_add i j x hf hg

theorem X_mul (a : Channel d) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space d) :
    X a (fun y => f y*g y) x = X a f x*g x + f x*X a g x :=
  (direction a).product hf hg x

@[fun_prop] theorem smooth_X (a : Channel d) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (X a f) := (direction a).smooth hf

theorem X_scale (a : Channel d) (c : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    X a (fun y => c*f y) x = c * X a f x := by
  rw [X_mul a contDiff_const hf]
  rw [X_const,zero_mul,zero_add]

theorem X_exp (a : Channel d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    X a (fun y => Real.exp (f y)) x = Real.exp (f x)*X a f x := by
  rcases a with i|⟨i,j⟩
  · exact D_exp i x hf
  · exact rot_exp i j x hf

theorem X_euler (a : Channel d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    X a (euler f) x = euler (X a f) x + degree a * X a f x := by
  rcases a with i|⟨i,j⟩
  · simpa only [X,direction,Direction.act,degree,one_mul] using D_euler i hf x
  · simpa only [X,direction,Direction.act,degree,zero_mul,add_zero] using rot_euler i j hf x

def weights (M : Fin d → ℝ) (q : ℝ) : Channel d → ℝ
  | .inl i => M i
  | .inr _ => 1/(2*q)

def slide (v : Fin d → ℝ) : Channel d → ℝ
  | .inl i => v i
  | .inr _ => 0

theorem channels (F : Channel d → ℝ) :
    (∑ a, F a) = (∑ i, F (.inl i)) + ∑ i, ∑ j, F (.inr (i,j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]

def laplace (w : Channel d → ℝ) (f : Space d → ℝ) (x : Space d) :=
  ∑ a, w a * X a (X a f) x

def carré (w : Channel d → ℝ) (f g : Space d → ℝ) (x : Space d) :=
  ∑ a, w a * (X a f x * X a g x)

def gamma (w : Channel d → ℝ) (f : Space d → ℝ) := carré w f f

@[fun_prop] theorem smooth_laplace (w : Channel d → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (laplace w f) := by
  unfold laplace X
  fun_prop

@[fun_prop] theorem smooth_carré (w : Channel d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (carré w f g) := by
  unfold carré X
  fun_prop

@[fun_prop] theorem smooth_gamma (w : Channel d → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gamma w f) := smooth_carré w hf hf

end
end Landau.Velocity
