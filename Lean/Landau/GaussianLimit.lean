module

public import Landau.GaussianL1

@[expose] public section

/-!
# Removal of Gaussian smoothing in L¹

The input is any integrable nonnegative function. No moment or weak
derivative is required for the L¹ statement.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {ρ σ : Space d → ℝ} {r s : ℕ → ℝ}
  (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n)
  (hr₀ : Tendsto r atTop (𝓝 1)) (hs₀ : Tendsto s atTop (𝓝 0))

section
include hr hs hr₀ hs₀

theorem gaussianOp_pointwise (hc : Continuous ρ) (hk : HasCompactSupport ρ)
    (x : Space d) :
    Tendsto (fun n => gaussianOp ρ (r n) (s n) x) atTop (𝓝 (ρ x)) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  let Y (n : ℕ) (y : Space d) := (r n)⁻¹ • (x - Real.sqrt (s n) • y)
  let F (n : ℕ) (y : Space d) := gauss 1 y * ρ (Y n y)
  have hy (y : Space d) : Tendsto (fun n => Y n y) atTop (𝓝 x) := by
    have ht := (hr₀.inv₀ one_ne_zero).smul
      ((tendsto_const_nhds (x := x)).sub (hs₀.sqrt.smul_const y))
    simpa only [inv_one,Real.sqrt_zero,zero_smul,sub_zero,one_smul] using! ht
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hc' : Continuous (F n) := by unfold F Y; fun_prop
    exact hc'.aestronglyMeasurable
  have hb (n : ℕ) (y : Space d) : ‖F n y‖ ≤ gauss 1 y * C := by
    unfold F
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (gauss_pos y zero_lt_one)]
    exact mul_le_mul_of_nonneg_left (hC _) (gauss_pos _ zero_lt_one).le
  have ht := tendsto_integral_of_dominated_convergence
    (fun y : Space d => gauss 1 y * C) (F := F) (f := fun y => gauss 1 y * ρ x)
    hm ((integrable_gauss d zero_lt_one).mul_const C) (fun n => ae_of_all _ (hb n))
    (ae_of_all _ fun y => ((hc.tendsto x).comp (hy y)).const_mul (gauss 1 y))
  rw [integral_mul_const,integral_gauss d zero_lt_one,one_mul] at ht
  simp_rw [fun n => op_scaled ρ (hr n) (hs n) x]
  simpa only [one_pow,inv_one,one_mul] using! (((hr₀.pow d).inv₀ (by simp)).mul ht)

theorem gaussianOp_compact (h : Density ρ) (hc : Continuous ρ) (hk : HasCompactSupport ρ) :
    Tendsto (fun n => ∫ x, |gaussianOp ρ (r n) (s n) x - ρ x|) atTop (𝓝 0) :=
  density_L1_tendsto_of_pointwise
    (fun n => (mean_op h.integrable (r n) (hs n)).integrable)
    h.integrable (fun n => op_nonneg h.nonneg (r n) (hs n)) h.nonneg
    (fun n => (mean_op h.integrable (r n) (hs n)).value)
    (gaussianOp_pointwise hr hs hr₀ hs₀ hc hk)

end

theorem Density.approx_compact (h : Density ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Space d → ℝ, Density φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
      (∫ x, |ρ x - φ x|) ≤ ε := by
  obtain ⟨ψ,hk,he,hc,hi⟩ := h.integrable.exists_hasCompactSupport_integral_sub_le hε
  refine ⟨fun x => |ψ x|,⟨hi.abs,fun _ => abs_nonneg _⟩,hc.abs,hk.abs,?_⟩
  refine (integral_mono (h.integrable.sub hi.abs).abs
    (h.integrable.sub hi).norm ?_).trans he
  intro x
  simpa only [Pi.sub_apply,Pi.abs_apply,Real.norm_eq_abs,abs_of_nonneg (h.nonneg x)]
    using! abs_abs_sub_abs_le (ρ x) (ψ x)

theorem integral_triangle {a b c : Space d → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) :
    (∫ x, |a x - c x|) ≤ (∫ x, |a x - b x|) + (∫ x, |b x - c x|) := by
  have hi : Integrable (fun x => |a x - b x|) := (ha.sub hb).abs
  have hj : Integrable (fun x => |b x - c x|) := (hb.sub hc).abs
  rw [← integral_add hi hj]
  exact integral_mono (ha.sub hc).abs (hi.add hj) fun x => abs_sub_le _ _ _

theorem Density.gaussian_L1 (h : Density ρ) (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n)
    (hr₀ : Tendsto r atTop (𝓝 1)) (hs₀ : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |mix (densityMeasure ρ) (r n) (s n) x - ρ x|) atTop (𝓝 0) := by
  simp_rw [h.mix_op]
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n =>
    ha.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro ε hε
  obtain ⟨φ,hφ,hc,hk,herr⟩ := h.approx_compact (show 0 < ε/3 by positivity)
  have ht := gaussianOp_compact hr hs hr₀ hs₀ hφ hc hk
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n hn
  have hi := (mean_op h.integrable (r n) (hs n)).integrable
  have hj := (mean_op hφ.integrable (r n) (hs n)).integrable
  have ha := integral_triangle hi hj h.integrable
  have hb := integral_triangle hj hφ.integrable h.integrable
  have he := op_contraction h.integrable hφ.integrable (r n) (hs n)
  have herr' : (∫ x, |φ x - ρ x|) ≤ ε/3 := by simp_rw [abs_sub_comm (φ _)]; exact herr
  change (∫ x, |gaussianOp φ (r n) (s n) x - φ x|) < ε/3 at hn
  linarith only [ha,hb,he,herr,herr',hn]

theorem Density.root_limit (h : Density ρ) (hs : Standard (densityMeasure ρ)) : RootLimit h hs :=
  densityRootL2_tendsto_of_L1 (fun n => (hs.reg_density n).integrable) h.integrable
    (fun n => (hs.reg_density n).nonneg) h.nonneg
    (h.gaussian_L1 (fun n => (rescaling_reg n).1)
      (fun n => (rescaling_reg n).2.1) tendsto_regR tendsto_regS)

end
end Landau.Velocity
