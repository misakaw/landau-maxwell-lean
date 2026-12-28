module
public import Sharp.BlurGaussian28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}


variable [IsProbabilityMeasure μ]

theorem integrable_pair (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hs : 0 < s) (ht : 0 < t) (a : ℝ) (x : Space d) :
    Integrable (fun p : Space d × Space d =>
      kernel 1 s p.2 p.1 * kernel a t x p.2) (μ.prod volume) := by
  have h := ((Mean.const (μ := μ) 1).shift (mean_gauss d hs) 1).integrable
  simp only [one_mul] at h
  let c := (Real.sqrt (Real.pi*(2*t)))⁻¹ ^ d
  have hm : Continuous (fun p : Space d × Space d =>
      kernel 1 s p.2 p.1 * kernel a t x p.2) := by
    unfold kernel
    fun_prop
  refine (h.mul_const c).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (kernel_pos _ _ _ hs) (kernel_pos _ _ _ ht))]
  exact mul_le_mul_of_nonneg_left (gauss_bound _ ht) (kernel_pos _ _ _ hs).le

theorem mix_comp (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hs : 0 < s) (ht : 0 < t) (a : ℝ) (x : Space d) :
    mix (law (logMix μ 1 s)) a t x = mix μ a (t+a^2*s) x := by
  have hi := integrable_pair μ hs ht a x
  have hh := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  dsimp only at hh
  simp_rw [integral_mul_const,kernel_comp hs ht] at hh
  rw [mix,law_integral (smooth_logMix μ 1 hs)]
  simp_rw [exp_logMix μ 1 hs]
  exact hh

theorem log_comp (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hs : 0 < s) (ht : 0 < t) (a : ℝ) :
    logMix (law (logMix μ 1 s)) a t = logMix μ a (t+a^2*s) := by
  funext x
  simp only [logMix,mix_comp μ hs ht]

theorem mix_scale {ρ : Measure (Space d)} (h : MeasurePreserving (fun x => a • x) μ ρ)
    (ht : 0 < t) : logMix ρ 1 t = logMix μ a t := by
  funext x
  unfold logMix mix
  have hi : Mean ρ (∫ y, kernel 1 t x y ∂ρ) (kernel 1 t x) := by
    have : IsProbabilityMeasure ρ := by
      constructor
      rw [← h.map_eq,Measure.map_apply h.measurable MeasurableSet.univ,preimage_univ,measure_univ]
    exact ⟨integrable_kernel_right x 1 ρ ht,rfl⟩
  exact congrArg Real.log <| (hi.preserving h).value.symm.trans
    (by apply integral_congr_ae; filter_upwards with y; simp [kernel])

#print axioms log_comp
#print axioms mix_scale

end Blur

end
end Landau.Sharp
