module

public import Landau.GaussianBackward

@[expose] public section

/-! Time evolution of a centered Gaussian under the isotropic backward generator. -/

namespace Landau.Velocity.Radial
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {φ : Space d → ℝ} {a b t s ε η : ℝ}

def factor (t : ℝ) : ℝ := Real.exp (-2*t)
def variance (a t : ℝ) : ℝ := 1 + factor t * (a-1)
def speed (a t : ℝ) : ℝ := (1-variance a t) / variance a t

theorem factor_pos (t : ℝ) : 0 < factor t := Real.exp_pos _
theorem factor_le (ht : 0 ≤ t) : factor t ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

theorem var_pos (ha : 0 < a) (ht : 0 ≤ t) : 0 < variance a t := by
  unfold variance
  nlinarith [mul_pos (factor_pos t) ha,factor_le ht]

theorem var_deriv (a t : ℝ) : HasDerivAt (variance a) (2*(1-variance a t)) t := by
  have h := (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp.mul_const (a-1)).const_add 1
  rw [show 2*(1-variance a t) = Real.exp (-2*t) * (-2*1) * (a-1) by
    unfold variance factor
    ring]
  exact h

@[fun_prop] theorem var_cont (a : ℝ) : Continuous (variance a) :=
  continuous_iff_continuousAt.mpr fun t => (var_deriv a t).continuousAt

theorem euler_eq (φ : Space d → ℝ) (x : Space d) :
    fderiv ℝ φ x x = euler φ x := by
  simpa only [smul_eq_mul,ContinuousLinearMap.coe_coe,euler,D] using
    (expand_linear (fderiv ℝ φ x).toLinearMap x).symm

def lifted (a : ℝ) (φ : Space d → ℝ) (t : ℝ) (x : Space d) :=
  gauss 1 x * φ (Real.sqrt (variance a t) • x)

theorem lifted_eq (hv : 0 < variance a t) (φ : Space d → ℝ) :
    gaussPair (variance a t) φ = ∫ x, lifted a φ t x := gaussian_substitution hv φ

@[fun_prop] theorem lifted_cont (hφ : Continuous φ) (a t : ℝ) :
    Continuous (lifted a φ t) := by
  unfold lifted
  exact (smooth_gauss _).continuous.mul (by fun_prop)

theorem lifted_bound (hφ : Continuous φ) (hc : HasCompactSupport φ) (a : ℝ) :
    ∃ B : Space d → ℝ, Integrable B ∧ ∀ x t, ‖lifted a φ t x‖ ≤ B x := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ
  refine ⟨_,(integrable_gauss d zero_lt_one).mul_const C,fun x t => ?_⟩
  unfold lifted
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (gauss_pos x zero_lt_one)]
  exact mul_le_mul_of_nonneg_left (hC _) (gauss_pos _ zero_lt_one).le

theorem pair_cont (ha : 0 < a) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ht : 0 ≤ t) : ContinuousAt (fun u => gaussPair (variance a u) φ) t := by
  obtain ⟨B,hB,hb⟩ := lifted_bound hφ hc a
  have he : (fun u => gaussPair (variance a u) φ) =ᶠ[𝓝 t] fun u => ∫ x, lifted a φ u x := by
    filter_upwards [((var_cont a).continuousAt (x := t)).eventually
      (lt_mem_nhds (var_pos ha ht))] with u hu
    exact lifted_eq hu φ
  refine ContinuousAt.congr (f := fun u => ∫ x, lifted a φ u x) ?_ he.symm
  apply continuousAt_of_dominated (F := lifted a φ)
    (.of_forall fun u => (lifted_cont hφ a u).aestronglyMeasurable)
    (.of_forall fun u => ae_of_all _ fun x => hb x u) hB
  exact ae_of_all _ fun x => by unfold lifted; fun_prop

theorem lifted_deriv (hv : 0 < variance a t) (hφ : ContDiff ℝ ∞ φ) (x : Space d) :
    HasDerivAt (fun u => lifted a φ u x) (speed a t * lifted a (euler φ) t x) t := by
  have hv' := Real.sqrt_pos.mpr hv
  have he : 2*(1-variance a t) / (2*Real.sqrt (variance a t)) =
      speed a t * Real.sqrt (variance a t) := by
    unfold speed
    field_simp
    rw [Real.sq_sqrt hv.le,mul_comm]
  have h := ((var_deriv a t).sqrt hv.ne').smul_const x
  rw [he,mul_smul] at h
  have hh := ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).const_mul
    (gauss 1 x)
  rw [map_smul,smul_eq_mul,euler_eq,mul_left_comm] at hh
  exact hh

theorem pair_deriv (ha : 0 < a) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ht : 0 ≤ t) : HasDerivAt (fun u => gaussPair (variance a u) φ)
      (gaussPair (variance a t) (backward (fun _ => 1) φ)) t := by
  have hv := var_pos ha ht
  have hv' := (var_cont a).continuousAt (x := t)
  have hs : ContinuousAt (speed a) t := (continuousAt_const.sub hv').div hv' hv.ne'
  obtain ⟨B,hB,hb⟩ := lifted_bound (smooth_euler hφ).continuous (euler_compact hc) a
  obtain ⟨A,hA,ha'⟩ := lifted_bound hφ.continuous hc a
  let K := ‖speed a t‖ + 1
  have hK : 0 < K := by unfold K; positivity
  have hn : {u | 0 < variance a u ∧ ‖speed a u‖ < K} ∈ 𝓝 t :=
    inter_mem (hv'.eventually (lt_mem_nhds hv))
      (hs.norm.eventually (gt_mem_nhds (lt_add_one _)))
  have hm := lifted_cont (smooth_euler hφ).continuous a t
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := lifted a φ) (F' := fun u x => speed a u * lifted a (euler φ) u x) hn
    (.of_forall fun u => (lifted_cont hφ.continuous a u).aestronglyMeasurable)
    (hA.mono' (lifted_cont hφ.continuous a t).aestronglyMeasurable
      (ae_of_all _ fun x => ha' x t))
    (hm.const_mul (speed a t)).aestronglyMeasurable
    (ae_of_all _ fun x u hu => by
      rw [norm_mul]
      exact mul_le_mul hu.2.le (hb x u) (norm_nonneg _) hK.le)
    (hB.const_mul K) (ae_of_all _ fun x _ hu => lifted_deriv hu.1 hφ x)
  rw [gaussPair_backward hv hφ hc,lifted_eq hv (euler φ)]
  have hh := hi.2
  rw [integral_const_mul] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [hv'.eventually (lt_mem_nhds hv)] with u hu
  exact lifted_eq hu φ

end
end Landau.Velocity.Radial
