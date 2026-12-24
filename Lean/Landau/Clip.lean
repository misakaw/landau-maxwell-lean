module

public import Landau.Translated

@[expose] public section

/-!
# Backward equation on Gaussian tests

The residual of applying the backward operator to a cutoff test is the
radial multiplier plus a Cartesian cross term. Rotations of every cutoff
vanish identically.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {r : ℝ} {f : Space d → ℝ} (M : Fin d → ℝ) (n : ℕ) (x : Space d)

theorem backward_decompose (f : Space d → ℝ) :
    backward M f x = (∑ i, M i * D i (D i f) x) + backward 0 f x := by
  unfold backward
  rw [laplace_weights,laplace_weights]
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,add_sub_assoc]

namespace Translated
variable {x}

theorem sum {ι : Type*} (s : Finset ι) {g : ι → Space d → ℝ} (hr : r ≠ 0)
    (hg : ∀ i ∈ s, Translated x r (g i)) :
    Translated x r (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨hr,_,(GaussTerm.normal (show 0 < (1:ℝ) by norm_num)).scale 0,?_⟩
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).plus
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

variable (h : Translated x r f)
include h

theorem action (a : Channel d) : Translated x r (X a f) := by
  rcases a with i|⟨i,j⟩
  · exact h.partialD i
  · exact h.spin i j

theorem backward_test : Translated x r (backward M f) :=
  (sum Finset.univ h.1 (fun a _ => ((h.action a).action a).scale (weights M (order d) a))).minus
    (sum Finset.univ h.1 (fun i _ => (h.partialD i).coord i))

end Translated

def clip (n : ℕ) (f : Space d → ℝ) (x : Space d) := cut n x * f x

theorem clip_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (clip n f) :=
  (smooth_cut n).mul hf

theorem clip_compact (f : Space d → ℝ) : HasCompactSupport (clip n f) :=
  (cut_compact n).mul_right

theorem rot_clip (i j : Fin d) (hf : ContDiff ℝ ∞ f) :
    rot i j (clip n f) = clip n (rot i j f) := by
  funext y
  unfold clip
  rw [rot_mul i j y (smooth_cut n) hf,rot_cut,zero_mul,zero_add]

theorem DD_clip (i : Fin d) (hf : ContDiff ℝ ∞ f) :
    D i (D i (clip n f)) x = cut n x * D i (D i f) x +
      D i (D i (cut n)) x * f x + 2 * (D i (cut n) x * D i f x) := by
  have he : D i (clip n f) = fun y => D i (cut n) y * f y + cut n y * D i f y :=
    funext fun y => D_mul i y (smooth_cut n) hf
  rw [he,D_add i x (by fun_prop) (by fun_prop),D_mul i x (smooth_D i (smooth_cut n)) hf,
    D_mul i x (smooth_cut n) (smooth_D i hf)]
  ring

def clipCross (M : Fin d → ℝ) (n : ℕ) (f : Space d → ℝ) (x : Space d) :=
  ∑ i, M i * (D i (cut n) x * D i f x)

theorem backward_clip (hf : ContDiff ℝ ∞ f) :
    backward M (clip n f) x =
      cut n x * backward M f x + multiplier M n x * f x + 2 * clipCross M n f x := by
  have h₁ : (∑ i, M i * D i (D i (clip n f)) x) =
      cut n x * (∑ i, M i * D i (D i f) x) +
      (∑ i, M i * D i (D i (cut n)) x) * f x + 2 * clipCross M n f x := by
    unfold clipCross
    rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [DD_clip n x i hf]; ring
  have h₂ : half (fun i j => rot i j (rot i j (clip n f)) x) =
      cut n x * half (fun i j => rot i j (rot i j f) x) := by
    rw [← half_mul]
    refine half_congr fun i j => ?_
    rw [rot_clip n i j hf,rot_clip n i j (smooth_rot i j hf)]
    rfl
  have h₃ : euler (clip n f) x = euler (cut n) x*f x + cut n x*euler f x :=
    euler_mul (smooth_cut n) hf x
  unfold backward multiplier
  rw [laplace_weights,laplace_weights,h₁,h₂,h₃]
  ring

end
end Landau.Velocity
