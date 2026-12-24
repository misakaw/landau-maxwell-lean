module

public import SemanticAudit.Compact
public import SemanticAudit.PDE

@[expose] public section

/-! An adjoint calculation using only compactly supported tests. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

open Landau.Velocity

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

variable {φ ψ : V d → ℝ}

/-- Local obligations for the averaged coefficients. These will be proved
from the two moment assumptions alone. -/
structure Coefficients (h : V d → ℝ) : Prop where
  matInt : ∀ (i j : Fin d) (v : V d), Integrable (fun w => a (v-w) i j * h w)
  vecInt : ∀ (i : Fin d) (v : V d), Integrable (fun w => (v i - w i) * h w)
  mat : ∀ i j, ContDiff ℝ ∞ (adiff h i j)
  vec : ∀ i, ContDiff ℝ ∞ (adrift h i)
  div : ∀ (i : Fin d) (v : V d), (∑ j, derivAt j (adiff h i j) v) = -adrift h i v

namespace Spatial

theorem d_mul (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (i : Fin d) (v : V d) :
    derivAt i (φ * ψ) v = φ v * derivAt i ψ v + ψ v * derivAt i φ v := by
  unfold derivAt
  rw [fderiv_mul (hφ.differentiable (by simp) v) (hψ.differentiable (by simp) v)]
  rfl

theorem d_cont (hφ : ContDiff ℝ 1 φ) (i : Fin d) : Continuous (derivAt i φ) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem d_smooth (hφ : ContDiff ℝ 2 φ) (i : Fin d) : ContDiff ℝ 1 (derivAt i φ) :=
  (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem d_zero (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (i : Fin d) :
    Mean volume 0 (derivAt i φ) := by
  have hi : Integrable (derivAt i φ) :=
    (d_cont hφ i).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (Pi.single i 1))
  have hj : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := φ) (g := fun _ => (1:ℝ)) (v := Pi.single i 1)
    (by simp only [mul_one]; exact hi) (by simp) (by simpa only [mul_one] using hj)
    (fun x _ => hφ.differentiable (by simp) x) (fun _ _ => differentiableAt_const _)
  exact ⟨hi,by simpa [derivAt] using he.symm⟩

theorem sum_zero {F : Fin d → V d → ℝ} (hF : ∀ i, Mean volume 0 (F i)) :
    Mean volume 0 (fun x => ∑ i, F i x) := by
  simpa using Mean.sum (s := Finset.univ) (a := fun _ => (0:ℝ)) (F := F) (fun i _ => hF i)

theorem adiff_symm (h : V d → ℝ) (i j : Fin d) : adiff h i j = adiff h j i := by
  funext v
  unfold adiff
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [a,eq_comm (a := i), mul_comm ((v-w) i)]

theorem flux_C1 (hA : Coefficients h) (hs : ContDiff ℝ 2 h) (i : Fin d) :
    ContDiff ℝ 1 (flux h i) := by
  unfold flux
  refine ContDiff.add (ContDiff.sum fun j _ => ?_) ?_
  · exact ((hA.mat i j).of_le (by simp)).mul (d_smooth hs j)
  · exact ((hA.vec i).of_le (by simp)).mul (hs.of_le (by norm_num))

def dual (h φ : V d → ℝ) (v : V d) : ℝ :=
  (∑ i, ∑ j, adiff h i j v * derivAt i (derivAt j φ) v)
    - 2 * ∑ i, adrift h i v * derivAt i φ v

theorem dual_kernel (hA : Coefficients h) (φ : V d → ℝ) (v : V d) :
    Mean volume (dual h φ v) (fun w => h w * K φ v w) := by
  have hm (i j : Fin d) : Mean volume (adiff h i j v) (fun w => a (v-w) i j * h w) :=
    ⟨hA.matInt i j v,rfl⟩
  have hn (i : Fin d) : Mean volume (adrift h i v) (fun w => (v i - w i) * h w) :=
    ⟨hA.vecInt i v,rfl⟩
  have he (i j : Fin d) : Mean volume (adiff h i j v * derivAt i (derivAt j φ) v)
      (fun w => h w * (a (v-w) i j * derivAt i (derivAt j φ) v)) := by
    rw [mul_comm]
    exact ((hm i j).scale _).congr fun _ => by ring
  have hf (i : Fin d) : Mean volume (adrift h i v * derivAt i φ v)
      (fun w => h w * ((v-w) i * derivAt i φ v)) := by
    rw [mul_comm]
    exact ((hn i).scale _).congr fun _ => by simp only [Pi.sub_apply]; ring
  refine ((Mean.sum (s := Finset.univ) fun i _ =>
    Mean.sum (s := Finset.univ) fun j _ => he i j).sub
      ((Mean.sum (s := Finset.univ) fun i _ => hf i).scale 2)).congr ?_
  intro w
  simp only [K, mul_sub, ← Finset.mul_sum]
  ring

theorem B_dual (hA : Coefficients h) (hh : Admissible h)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : B φ h = pairing h (dual h φ) := by
  unfold B pairing
  change (∫ p, integrand h φ p ∂(volume.prod volume)) = _
  rw [integral_prod _ (B_absolute hh hφ hc)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  exact (((dual_kernel hA φ v).scale (h v)).congr
    (g := fun w => integrand h φ (v,w)) fun w => by simp only [integrand]; ring).value

/-- The difference of two divergences of compactly supported fields. -/
def row (h φ : V d → ℝ) (i : Fin d) (v : V d) : ℝ :=
  derivAt i (φ * flux h i) v -
    ∑ j, derivAt j ((derivAt i φ * adiff h i j) * h) v

theorem row_zero (hA : Coefficients h) (hs : ContDiff ℝ 2 h)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin d) :
    Mean volume 0 (row h φ i) := by
  have hw := d_zero ((hφ.of_le (by simp : 1 ≤ (∞ : ℕ∞ω))).mul (flux_C1 hA hs i))
    (hc.mul_right (f' := flux h i)) i
  have hv (j : Fin d) :
      Mean volume 0 (derivAt j ((derivAt i φ * adiff h i j) * h)) := by
    apply d_zero
    · exact ((d_smooth (hφ.of_le (by simp)) i).mul ((hA.mat i j).of_le (by simp))).mul
        (hs.of_le (by norm_num))
    · exact ((hc.fderiv_apply ℝ (Pi.single i 1)).mul_right (f' := adiff h i j)).mul_right
  have he := hw.sub (sum_zero hv)
  rw [sub_zero] at he
  exact he

theorem row_expand (hA : Coefficients h) (hs : ContDiff ℝ 2 h)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (v : V d) :
    row h φ i v =
      derivAt i (flux h i) v * φ v - h v *
        ((∑ j, adiff h i j v * derivAt j (derivAt i φ) v) -
          2 * (adrift h i v * derivAt i φ v)) := by
  have hφ' := d_smooth (hφ.of_le (by simp)) i
  have he (j : Fin d) :
      derivAt j ((derivAt i φ * adiff h i j) * h) v =
      (adiff h i j v * derivAt j h v) * derivAt i φ v +
      derivAt j (adiff h i j) v * (h v * derivAt i φ v) +
      (adiff h i j v * derivAt j (derivAt i φ) v) * h v := by
    have hc : ContDiff ℝ 1 (adiff h i j) := (hA.mat i j).of_le (by simp)
    have hψ : ContDiff ℝ 1 (derivAt i φ * adiff h i j) := hφ'.mul hc
    rw [d_mul hψ (hs.of_le (by norm_num)), d_mul hφ' hc, Pi.mul_apply]
    ring
  rw [row,d_mul (hφ.of_le (by simp)) (flux_C1 hA hs i)]
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,hA.div]
  unfold flux
  ring

theorem row_sum (hA : Coefficients h) (hs : ContDiff ℝ 2 h)
    (hφ : ContDiff ℝ ∞ φ) (v : V d) :
    ∑ i, row h φ i v = strongOp h v * φ v - h v * dual h φ v := by
  have he : (∑ i, ∑ j, adiff h i j v * derivAt j (derivAt i φ) v) =
      ∑ i, ∑ j, adiff h i j v * derivAt i (derivAt j φ) v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [adiff_symm h j i]
  simp only [row_expand hA hs hφ, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, he, strongOp, dual]

/-- Positive-time divergence form implies the exact collision test integral.
There is no integration by parts at infinity against a derivative of the solution. -/
theorem strong_pairing (hA : Coefficients h) (hh : Admissible h)
    (hs : ContDiff ℝ 2 h) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    pairing (strongOp h) φ = B φ h := by
  have hr := sum_zero (row_zero hA hs hφ hc)
  have hcont : Continuous (strongOp h) :=
    continuous_finsetSum _ fun i _ => d_cont (flux_C1 hA hs i) i
  have hi : Integrable (fun v => strongOp h v * φ v) :=
    (hcont.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [B_dual hA hh hφ hc]
  have he : (fun v => h v * dual h φ v) =
      fun v => strongOp h v * φ v - ∑ i, row h φ i v := by
    funext v
    rw [row_sum hA hs hφ,sub_sub_cancel]
  unfold pairing
  rw [he,integral_sub hi hr.integrable,hr.value,sub_zero]

end Spatial

end
end Article
