module

public import Landau.RootPlane
public import Landau.Fourier

@[expose] public section

/-! Complex integration by parts using a common cutoff for the two real fluxes.
The product need only be differentiable with continuous coordinate derivatives. -/

namespace Landau.Fourier
open MeasureTheory Set Filter Topology Landau.Velocity
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000


theorem vanish_first {d : ℕ} {f : Space d → ℝ} (i : Fin d) (hf : Differentiable ℝ f)
    (hc : Continuous (D i f)) (hi : Integrable f) : Vanishes (D i f) := by
  have hpart (n : ℕ) : truncated (D i f) n = -∫ x, D i (cut n) x * f x := by
    have hd : HasCompactSupport (D i (cut n)) := (cut_compact n).fderiv_apply ℝ (e i)
    have hu : Integrable (fun x => D i (cut n) x * f x) :=
      ((smooth_D i (smooth_cut n)).continuous.mul hf.continuous).integrable_of_hasCompactSupport
        (hd.mul_right (f' := f))
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := cut n) (g := f) (v := e i)
      hu (cut_integrable n hc) (cut_integrable n hf.continuous)
      (fun x _ => (smooth_cut n).differentiable (by simp) x) (fun x _ => hf x)
  refine ⟨hc,?_⟩
  obtain ⟨C,hC⟩ := D_cut_bound (d := d)
  have hz : Tendsto (fun n => ∫ x, D i (cut n) x * f x) atTop (𝓝 (∫ _ : Space d, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C*‖f x‖) (fun n =>
      (smooth_D i (smooth_cut n)).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (hi.norm.const_mul C) ?_ ?_
    · refine fun n => ae_of_all _ fun x => ?_
      rw [norm_mul,Real.norm_eq_abs (D i (cut n) x)]
      exact mul_le_mul_of_nonneg_right (hC i n x) (norm_nonneg _)
    · exact ae_of_all _ fun x => by simpa using (D_cut_limit i x).mul_const (f x)
  rw [integral_zero] at hz
  have ht := hz.neg
  rw [neg_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (hpart n).symm)

abbrev Field := Space 2 → ℂ

def plusOp (u : Field) (x : Space 2) :=
  fderiv ℝ u x (e 0) + Complex.I * fderiv ℝ u x (e 1)

def minusOp (u : Field) (x : Space 2) :=
  fderiv ℝ u x (e 0) - Complex.I * fderiv ℝ u x (e 1)

variable {u v : Field}

theorem vanish_complex (hu : Differentiable ℝ u)
    (cu : ∀ i, Continuous (fun x => fderiv ℝ u x (e i))) (hi : Integrable u) :
    Vanishes (fun x => (plusOp u x).re) := by
  have hv (i : Fin 2) (L : ℂ →L[ℝ] ℝ) : Vanishes (fun x => L (fderiv ℝ u x (e i))) := by
    have he : D i (L ∘ u) = (fun x => L (fderiv ℝ u x (e i))) := by
      funext x
      rw [D,(L.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv]
      rfl
    rw [← he]
    exact vanish_first i (L.differentiable.comp hu) (he.symm ▸ (L.continuous.comp (cu i)))
      (L.integrable_comp hi)
  apply ((hv 0 Complex.reCLM).sub (hv 1 Complex.imCLM)).congr
  intro x
  rw [plusOp,Complex.add_re,Complex.I_mul_re,sub_eq_add_neg]
  rfl

theorem conjugate_diff (hv : Differentiable ℝ v) : Differentiable ℝ (fun x => star (v x)) :=
  Complex.conjCLE.differentiable.comp hv

theorem conjugate_D (hv : Differentiable ℝ v) (x y : Space 2) :
    fderiv ℝ (fun z => star (v z)) x y = star (fderiv ℝ v x y) := by
  change fderiv ℝ (Complex.conjCLE ∘ v) x y = _
  rw [(Complex.conjCLE.hasFDerivAt.comp x (hv x).hasFDerivAt).fderiv]
  rfl

theorem prod_D (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (x y : Space 2) :
    fderiv ℝ (fun z => u z * star (v z)) x y =
      u x * star (fderiv ℝ v x y) + star (v x) * fderiv ℝ u x y := by
  have he := (hu x).hasFDerivAt.mul ((conjugate_diff hv) x).hasFDerivAt
  change fderiv ℝ (u * fun z => star (v z)) x y = _
  rw [he.fderiv]
  change u x * (fderiv ℝ (fun z => star (v z)) x y) + star (v x) * fderiv ℝ u x y = _
  rw [conjugate_D hv]

theorem prod_plus (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (x : Space 2) :
    plusOp (fun z => u z * star (v z)) x =
      plusOp u x * star (v x) + u x * star (minusOp v x) := by
  unfold plusOp minusOp
  rw [prod_D hu hv,prod_D hu hv]
  simp only [Complex.star_def,map_sub,map_mul,Complex.conj_I]
  ring

theorem prod_vanish (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (cu : ∀ i, Continuous (fun x => fderiv ℝ u x (e i)))
    (cv : ∀ i, Continuous (fun x => fderiv ℝ v x (e i)))
    (iu : MemLp u 2 volume) (iv : MemLp v 2 volume) :
    Vanishes (fun x => (plusOp u x * star (v x)).re + (u x * star (minusOp v x)).re) := by
  have hd : Differentiable ℝ (fun x => u x * star (v x)) := hu.mul (conjugate_diff hv)
  have hc (i : Fin 2) : Continuous (fun x => fderiv ℝ (fun z => u z * star (v z)) x (e i)) := by
    simp_rw [prod_D hu hv]
    exact (hu.continuous.mul (cv i).star).add (hv.continuous.star.mul (cu i))
  exact (vanish_complex hd hc (iu.integrable_mul iv.star)).congr fun x => by
    rw [prod_plus hu hv,Complex.add_re]

end
end Landau.Fourier
