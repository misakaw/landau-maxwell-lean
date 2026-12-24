module

public import Landau.BoundedPath
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Uniqueness for the measure problem in principal axes

Evolve both laws by the same regularization. Equality of diffusion
coefficients follows by a scalar integrating factor. The damped L²
argument applies; equality of the original measures follows by weak
convergence as the regularization is removed.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {U V R : Path d} {M N : ℝ → Fin d → ℝ} {t b r s : ℝ}

variable {ν ξ : Curve d}

theorem MomentFlow.diffusivity_unique (h : MomentFlow ν) (k : MomentFlow ξ)
    (h₀ : ν 0 = ξ 0) (ht : 0 ≤ t) : diffusivity (ν t) = diffusivity (ξ t) := by
  rcases ht.eq_or_lt with hzero|ht
  · rw [← hzero,h₀]
  funext i
  let c := 4*(d:ℝ)/order d
  let F := fun u => Real.exp (c*u) * (diffusivity (ν u) i - diffusivity (ξ u) i)
  have hc : ContinuousOn F (Icc 0 t) :=
    ((show Continuous (fun u => Real.exp (c*u)) by fun_prop).continuousOn.mul
      ((h.coefficient_cont i).sub (k.coefficient_cont i))).mono
        (fun _ hu => hu.1)
  have hd (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivAt F 0 u := by
    have hh := (((hasDerivAt_id' u).const_mul c).exp).mul
      ((h.coefficient_diff i u hu.1).sub (k.coefficient_diff i u hu.1))
    apply HasDerivAt.congr_deriv hh
    simp only [Pi.sub_apply,driftRate,c]
    ring
  obtain ⟨u,_,he⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) ht hc hd
  have hz := (div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr ht).ne'
  simp only [F,h₀,sub_self,mul_zero,sub_zero] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne')

theorem MomentFlow.bounded_path (h : MomentFlow ν) (r : ℝ) (hs : 0 < s) :
    BoundedPath (flowDensity ν r s) := by
  refine ⟨h.joint_density r hs,?_,?_,?_⟩
  · intro t ht x
    let _ := (h.normal t ht).prob
    exact (mix_pos x r (ν t) hs).le
  · intro t ht
    let _ := (h.normal t ht).prob
    exact mean_mix _ r hs
  · let C := (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d
    refine ⟨C,fun t ht x => ?_⟩
    let _ := (h.normal t ht).prob
    exact (integral_mono (integrable_kernel_right x r (ν t) hs)
      (integrable_const C) (fun y => gauss_bound (x-r • y) hs)).trans_eq (by simp)

theorem MomentFlow.unique_regularizations (h : MomentFlow ν) (k : MomentFlow ξ)
    (h₀ : ν 0 = ξ 0) (hrs : Rescaling r s) (ht : 0 ≤ t) :
    mix (ν t) r s = mix (ξ t) r s := by
  have hu : Evolves (flowCoeff ν r s) (flowDensity ν r s) :=
    fun x _ ha => h.density_deriv x hrs ha
  have hv : Evolves (flowCoeff ν r s) (flowDensity ξ r s) := by
    intro x u ha
    unfold fieldWeights flowCoeff
    rw [h.diffusivity_unique k h₀ ha.le]
    exact k.density_deriv x hrs ha
  have he : flowDensity ν r s 0 = flowDensity ξ r s 0 := by rw [flowDensity,flowDensity,h₀]
  exact (h.bounded_path r hrs.2.1).unique (k.bounded_path r hrs.2.1)
    h.dim h.coeff_continuous (h.allowed hrs) hu hv he ht

theorem MomentFlow.unique (h : MomentFlow ν) (k : MomentFlow ξ)
    (h₀ : ν 0 = ξ 0) (ht : 0 ≤ t) : ν t = ξ t := by
  let _ := (h.normal t ht).prob
  let _ := (k.normal t ht).prob
  exact eq_of_mix_eq fun n => h.unique_regularizations k h₀ (rescaling_reg n) ht

end
end Landau.Velocity
