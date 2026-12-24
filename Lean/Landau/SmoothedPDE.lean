module

public import Landau.KernelIdentity

@[expose] public section

/-! Classical time equation for the Gaussian regularization. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {d : ℕ} (M : Fin d → ℝ) {f : Space d → ℝ} (x : Space d)

theorem generator_expansion (hd : 2 ≤ d) (hf : ContDiff ℝ ∞ f) :
    generator (weights M (order d)) f x =
      (∑ i, ∑ j, (tensor x i j + if i = j then M i else 0) * D i (D j f) x) +
      (d:ℝ)*f x := by
  have h := backward_expansion M x hd hf
  unfold backward at h
  change laplace _ _ _ - euler f x = _ - 2 * euler f x at h
  unfold generator
  linarith only [h]

variable (μ : Measure (Space d)) [IsFiniteMeasure μ] (r : ℝ) {s : ℝ} (i j : Fin d)

theorem mean_D_kernel (hs : 0 < s) : Mean μ (D i (mix μ r s) x)
    (fun y => D i (fun z => kernel r s z y) x) := by
  refine ⟨?_,(D_mix i x r μ hs).symm⟩
  unfold kernel
  simp_rw [fun y : Space d => D_translate i x (r • y) (smooth_gauss s)]
  exact ((GaussTerm.normal hs).partialD i).affine_integrable μ x r

theorem mean_DD_kernel (hs : 0 < s) : Mean μ (D i (D j (mix μ r s)) x)
    (fun y => D i (D j (fun z => kernel r s z y)) x) := by
  refine ⟨?_,(DD_mix i j x r μ hs).symm⟩
  simp_rw [fun y : Space d => DD_kernel_left i j x y r s]
  exact (((GaussTerm.normal hs).partialD j).partialD i).affine_integrable μ x r

theorem mean_generator_kernel (hd : 2 ≤ d) (hs : 0 < s) :
    Mean μ (generator (weights M (order d)) (mix μ r s) x)
      (fun y => generator (weights M (order d)) (fun z => kernel r s z y) x) := by
  have h₀ : Mean μ (mix μ r s x) (kernel r s x) := ⟨integrable_kernel_right x r μ hs,rfl⟩
  have h₁ := Mean.univ fun i => Mean.univ fun j => (mean_DD_kernel x μ r i j hs).scale
    (tensor x i j + if i = j then M i else 0)
  rw [generator_expansion _ x hd (smooth_mix r μ hs)]
  exact (h₁.add (h₀.scale (d:ℝ))).congr fun y =>
    (generator_expansion _ x hd (smooth_kernel_left y r s)).symm

theorem pairing_kernel (hd : 2 ≤ d) (hs : 0 < s) :
    pairing μ (backward M (kernel r s x)) =
      generator (weights (smoothedCoeff M r s) (order d)) (mix μ r s) x := by
  unfold pairing
  simp_rw [fun y => kernel_identity x y r s M hs]
  exact (mean_generator_kernel _ x μ r hd hs).value

variable {r}

def flowCoeff (ν : Curve d) (r s : ℝ) (t : ℝ) := smoothedCoeff (diffusivity (ν t)) r s
def flowDensity (ν : Curve d) (r s : ℝ) (t : ℝ) := mix (ν t) r s
def flowLog (ν : Curve d) (r s : ℝ) (t : ℝ) := logMix (ν t) r s
def flowRhs (ν : Curve d) (r s : ℝ) (t : ℝ) :=
  generator (fieldWeights (flowCoeff ν r s) t) (flowDensity ν r s t)

structure MomentFlow (ν : Curve d) : Prop extends NormalizedWeak ν where
  coefficient_cont : ∀ i, ContinuousOn (fun t => diffusivity (ν t) i) (Ici 0)
  coefficient_diff : ∀ i t, 0 < t → HasDerivAt (fun z => diffusivity (ν z) i)
    (driftRate (diffusivity (ν t)) (order d) i) t

namespace MomentFlow
variable {ν : Curve d} (h : MomentFlow ν) (hrs : Rescaling r s)
include h hrs

theorem density_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z => flowDensity ν r s z x) (flowRhs ν r s t x) t := by
  let _ := h.finite t ht.le
  have h₀ := h.test_derivative (Translated.kernel_test x hrs.1 hrs.2.1)
    (fun i => (h.coefficient_cont i).mono Ioi_subset_Ici_self) ht
  rw [pairing_kernel _ _ _ _ h.dim hrs.2.1] at h₀
  exact h₀

omit hrs in
theorem coeff_continuous (k : Fin d) :
    ContinuousOn (fun t => flowCoeff ν r s t k) (Ici 0) :=
  (continuousOn_const.mul (h.coefficient_cont k)).add continuousOn_const

theorem coeff_deriv (k : Fin d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z => flowCoeff ν r s z k)
      (driftRate (flowCoeff ν r s t) (order d) k) t := by
  have hh := ((h.coefficient_diff k t ht).const_mul (r^2)).add_const s
  have he : driftRate (flowCoeff ν r s t) (order d) k =
      r^2 * driftRate (diffusivity (ν t)) (order d) k := by
    unfold driftRate flowCoeff smoothedCoeff
    rw [show 1 - (r^2 * diffusivity (ν t) k + s) = r^2*(1-diffusivity (ν t) k) by
      linarith only [hrs.2.2]]
    ring
  rw [he]
  exact hh

end MomentFlow
end
end Landau.Velocity
