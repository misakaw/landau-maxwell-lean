module

public import Landau.Multiplier

@[expose] public section

/-! Integration of the generator against the cutoff. -/

namespace Landau.Velocity
open MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {f g : Space d → ℝ} (M : Fin d → ℝ) (q : ℝ) (n : ℕ) (i j : Fin d)

theorem compact_parts (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport g) :
    (∫ x, g x*D i f x) = -∫ x, D i g x*f x := by
  have h₁ : Integrable (fun x => D i g x * f x) :=
    ((smooth_D i hg).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ (e i)).mul_right (f' := f))
  have h₂ : Integrable (fun x => g x * D i f x) :=
    (hg.continuous.mul (smooth_D i hf).continuous).integrable_of_hasCompactSupport
      (hc.mul_right (f' := D i f))
  have h₃ : Integrable (fun x => g x * f x) :=
    (hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport (hc.mul_right (f' := f))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := g) (g := f)
    (v := e i) h₁ h₂ h₃ (fun x _ => hg.differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)

theorem truncated_second (hf : ContDiff ℝ ∞ f) :
    truncated (D i (D i f)) n = ∫ x, D i (D i (cut n)) x * f x := by
  rw [truncated_parts i n (smooth_D i hf),compact_parts i (smooth_D i (smooth_cut n)) hf
    ((cut_compact n).fderiv_apply ℝ (e i)),neg_neg]

theorem truncated_sum {ι : Type*} {s : Finset ι} {F : ι → Space d → ℝ}
    (hF : ∀ i ∈ s, Continuous (F i)) :
    truncated (fun x => ∑ k ∈ s, F k x) n = ∑ k ∈ s, truncated (F k) n := by
  unfold truncated
  simp only [Finset.mul_sum]
  exact integral_finsetSum s (f := fun i x => cut n x*F i x)
    (fun k hk => cut_integrable n (hF k hk))

theorem truncated_smul (c : ℝ) : truncated (fun x => c*f x) n = c * truncated f n := by
  unfold truncated
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)

theorem truncated_add (hf : Continuous f) (hg : Continuous g) :
    truncated (fun x => f x+g x) n = truncated f n + truncated g n := by
  unfold truncated
  simp only [mul_add]
  exact integral_add (cut_integrable n hf) (cut_integrable n hg)

theorem generator_decompose (hf : ContDiff ℝ ∞ f) :
    generator (weights M q) f =
      fun y => laplace (weights M q) f y + ∑ k, D k (fun x => x k*f x) y := by
  funext y
  unfold generator euler
  simp (disch := fun_prop) only [D_mul,D_coord,ite_true,one_mul]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem truncated_laplace (hf : ContDiff ℝ ∞ f) :
    truncated (laplace (weights M q) f) n =
      ∑ k, M k * ∫ x, D k (D k (cut n)) x * f x := by
  unfold laplace
  rw [truncated_sum n (F := fun a y => weights M q a*X a (X a f) y)
    (fun a _ => continuous_const.mul (smooth_X a (smooth_X a hf)).continuous)]
  simp_rw [truncated_smul]
  rw [channels]
  simp only [X,direction,Direction.act,weights,fun k => truncated_second n k hf,
    fun i j => truncated_rotation i j n (smooth_rot i j hf),mul_zero,
    Finset.sum_const_zero,add_zero]

theorem truncated_generator (hf : ContDiff ℝ ∞ f) :
    truncated (generator (weights M q) f) n = ∫ x, multiplier M n x * f x := by
  have h₀ (k : Fin d) : ContDiff ℝ ∞ (fun x => x k*f x) := by fun_prop
  have hc (k : Fin d) := (smooth_D k (h₀ k)).continuous
  have h₁ (k : Fin d) : Integrable (fun x => M k * (D k (D k (cut n)) x * f x)) :=
    (((smooth_D k (smooth_D k (smooth_cut n))).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      ((((cut_compact n).fderiv_apply ℝ (e k)).fderiv_apply ℝ (e k)).mul_right (f' := f))).const_mul _
  have h₂ (k : Fin d) : Integrable (fun x => D k (cut n) x * (x k*f x)) :=
    ((smooth_D k (smooth_cut n)).continuous.mul (h₀ k).continuous).integrable_of_hasCompactSupport
      (((cut_compact n).fderiv_apply ℝ (e k)).mul_right (f' := fun x => x k*f x))
  have hH : Continuous (fun y => ∑ k, D k (fun x => x k*f x) y) :=
    continuous_finsetSum _ (fun k _ => hc k)
  rw [generator_decompose M q hf,truncated_add n (smooth_laplace _ hf).continuous hH,
    truncated_laplace M q n hf,truncated_sum n (F := fun k => D k (fun x => x k*f x))
      (fun k _ => hc k)]
  have hm : (fun x => multiplier M n x*f x) =
      fun x => (∑ k, M k*(D k (D k (cut n)) x * f x)) -
        ∑ k, D k (cut n) x*(x k*f x) := by
    funext x
    unfold multiplier euler
    rw [sub_mul,Finset.sum_mul,Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hm,integral_sub (integrable_finsetSum _ (fun k _ => h₁ k))
      (integrable_finsetSum _ (fun k _ => h₂ k)),
    integral_finsetSum _ (fun k _ => h₁ k),integral_finsetSum _ (fun k _ => h₂ k)]
  simp only [fun k => truncated_parts k n (h₀ k),integral_const_mul,Finset.sum_neg_distrib,
    sub_eq_add_neg]

end
end Landau.Velocity
