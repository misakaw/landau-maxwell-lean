module

public import Landau.IsotropicPath

@[expose] public section

/-! The backward generator tested against a centered Gaussian of any variance. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000

variable {d : ℕ} {φ u : Space d → ℝ} {s : ℝ}

def gaussPair (s : ℝ) (φ : Space d → ℝ) := ∫ x, gauss s x * φ x

theorem mean_gaussPair (s : ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Mean volume (gaussPair s φ) (fun x => gauss s x * φ x) :=
  ⟨((smooth_gauss s).continuous.mul hφ).integrable_of_hasCompactSupport
    (hc.mul_left (f := gauss s)),rfl⟩

theorem field_gradientOf (c : Channel d) (u : Space d → ℝ) :
    fieldComponent (gradientOf u) c = X c u := by rcases c with i|⟨i,j⟩ <;> rfl

theorem gauss_X_parts (c : Channel d) (s : ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    gaussPair s (X c (X c φ)) = -∫ x, X c (gauss s) x * X c φ x := by
  have he := (smooth_weak_gradient (smooth_gauss s (d := d))).channel_parts
    (smooth_gauss s).continuous.locallyIntegrable c _ (smooth_X c hφ) (compact_X c hc)
  rw [field_gradientOf] at he
  rw [he,neg_neg]
  rfl

theorem gauss_rot_zero (s : ℝ) (i j : Fin d) (x : Space d) : rot i j (gauss s) x = 0 := by
  rw [rot,D_gauss,D_gauss]
  ring

theorem gaussPair_rot (s : ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i j : Fin d) : gaussPair s (rot i j (rot i j φ)) = 0 := by
  have he := gauss_X_parts (.inr (i,j)) s hφ hc
  change gaussPair s (rot i j (rot i j φ)) =
    -∫ x, rot i j (gauss s) x * rot i j φ x at he
  simpa only [gauss_rot_zero,zero_mul,integral_zero,neg_zero] using he

theorem gaussPair_cart (s : ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i : Fin d) : gaussPair s (D i (D i φ)) =
      (1/s) * gaussPair s (fun x => x i * D i φ x) := by
  have he := gauss_X_parts (.inl i) s hφ hc
  change gaussPair s (D i (D i φ)) = -∫ x, D i (gauss s) x * D i φ x at he
  rw [he,← integral_neg,gaussPair,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [D_gauss]
  ring

theorem gaussPair_laplace (s : ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    gaussPair s (laplace (weights (fun _ => 1) (order d)) φ) = (1/s) * gaussPair s (euler φ) := by
  let w := weights (fun _ : Fin d => (1:ℝ)) (order d)
  have hh := Mean.univ fun c => (mean_gaussPair s
    (smooth_X c (smooth_X c hφ)).continuous (compact_X c (compact_X c hc))).scale (w c)
  have he := Mean.univ fun i => mean_gaussPair s
    ((continuous_apply i).mul (smooth_D i hφ).continuous)
    ((compact_X (.inl i) hc).mul_left (f := fun x => x i))
  have hl : gaussPair s (laplace w φ) = ∑ c, w c * gaussPair s (X c (X c φ)) := by
    refine (hh.congr (g := fun x => gauss s x * laplace w φ x) ?_).value
    intro x
    rw [laplace,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hE : gaussPair s (euler φ) = ∑ i, gaussPair s (fun x => x i * D i φ x) := by
    exact (he.congr (g := fun x => gauss s x * euler φ x)
      (fun x => by simp only [euler,Finset.mul_sum,Pi.mul_apply])).value
  rw [hl,channels,hE,Finset.mul_sum]
  simp only [X,direction,Direction.act,w,weights,gaussPair_rot s hφ hc,
    gaussPair_cart s hφ hc,mul_zero,one_mul,Finset.sum_const_zero,add_zero]

theorem gaussPair_backward (hs : 0 < s) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    gaussPair s (backward (fun _ => 1) φ) = (1-s)/s * gaussPair s (euler φ) := by
  let w := weights (fun _ : Fin d => (1:ℝ)) (order d)
  have hl := mean_gaussPair s (smooth_laplace w hφ).continuous (compact_laplace w hc)
  have he := mean_gaussPair s (smooth_euler hφ).continuous (euler_compact hc)
  have hb : gaussPair s (backward (fun _ => 1) φ) = gaussPair s (laplace w φ) -
      gaussPair s (euler φ) :=
    ((hl.sub he).congr (g := fun x => gauss s x * backward (fun _ => 1) φ x)
      (fun x => (mul_sub _ _ _).symm)).value
  rw [hb,gaussPair_laplace s hφ hc]
  field_simp

end
end Landau.Velocity
