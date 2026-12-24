module

public import SemanticAudit.RootScore

@[expose] public section

/-! Identifying a distributional derivative: test at the scale of a differentiability point. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {u φ : Space d → ℝ} {G : VectorField d} {x : Space d} {r : ℝ}

/-- The similarity y ↦ x+r y. No units or isotropy of a law are required. -/
def zoom (x : Space d) (hr : 0 < r) : Similarity d where
  L := ({ toFun := fun y => r • y
          invFun := fun y => r⁻¹ • y
          map_add' := smul_add r
          map_smul' := fun k y => by rw [smul_comm]; rfl
          left_inv := fun y => inv_smul_smul₀ hr.ne' y
          right_inv := fun y => smul_inv_smul₀ hr.ne' y } :
          Space d ≃ₗ[ℝ] Space d).toContinuousLinearEquiv
  offset := x
  factor := r^2
  pos := pow_pos hr 2
  dot y z := (vdot_smul y z r r).trans (by rw [sq])

theorem zoom_act (x : Space d) (hr : 0 < r) (y : Space d) :
    (zoom x hr).act y = x + r • y := add_comm _ _

theorem zoom_test (x : Space d) (hr : 0 < r) (i : Fin d)
    (hφ : ContDiff ℝ ∞ φ) (y : Space d) :
    D i (φ ∘ (zoom x hr).symm.act) ((zoom x hr).act y) = r⁻¹ * D i φ y := by
  let P := zoom x hr
  have ha := ((hφ.differentiable (by simp) _).hasFDerivAt).comp (P.act y)
    (P.symm.hasFDeriv _)
  change D i (φ ∘ P.symm.act) (P.act y) = _
  rw [D, ha.fderiv, ContinuousLinearMap.comp_apply, P.symm_act]
  change fderiv ℝ φ y (r⁻¹ • e i) = _
  rw [map_smul]
  rfl

theorem integral_partial_zero (i : Fin d)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) : (∫ y, D i φ y) = 0 := by
  have hi := (smooth_weak_gradient (u := fun _ : Space d => (1:ℝ)) contDiff_const).parts
    i φ hφ hk
  simpa only [gradientOf, D_const,zero_mul,integral_zero,one_mul,eq_neg_iff_add_eq_zero,
    zero_add] using hi

def difference (u : Space d → ℝ) (x : Space d) (r : ℝ) (y : Space d) :=
  r⁻¹ * (u (x + r • y) - u x)

theorem zoom_parts (h : WeakGradient u G) (hu : Continuous u) (x : Space d)
    (hr : 0 < r) (i : Fin d) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ y, G (x + r • y) i * φ y) = -(∫ y, difference u x r y * D i φ y) := by
  let P := zoom x hr
  have hi := h.parts i _ (hφ.comp P.symm.smooth) (P.symm.compact hk)
  have hj := congrArg (fun a => P.jac*a) hi
  rw [mul_neg, ← P.integral_comp, ← P.integral_comp] at hj
  have hz (y : Space d) : D i (φ ∘ P.symm.act) (P.act y) = r⁻¹ * D i φ y :=
    zoom_test x hr i hφ y
  have ha (y : Space d) : P.act y = x + r • y := zoom_act _ _ _
  simp only [Function.comp_apply, P.symm_act, hz] at hj
  simp_rw [ha] at hj
  rw [hj]
  have hc := (smooth_D i hφ).continuous
  have hK : HasCompactSupport (D i φ) := hk.fderiv_apply ℝ _
  have hf : Integrable (fun y => u (x + r • y) * D i φ y) :=
    ((hu.comp (by fun_prop)).mul hc).integrable_of_hasCompactSupport hK.mul_left
  have hg : Integrable (fun y => u x * D i φ y) := (hc.integrable_of_hasCompactSupport hK).const_mul (u x)
  simp_rw [difference, mul_assoc, sub_mul, mul_left_comm (u _ ) r⁻¹]
  rw [integral_const_mul, integral_const_mul, integral_sub hf hg, integral_const_mul,
    integral_partial_zero i hφ hk, mul_zero, sub_zero]

theorem difference_limit (hu : Differentiable ℝ u) (x : Space d) (hφ : Continuous φ)
    (hk : HasCompactSupport φ) :
    Tendsto (fun r => ∫ y, difference u x r y * φ y) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y, fderiv ℝ u x y * φ y)) := by
  obtain ⟨C,hC,hb⟩ := (hu x).hasFDerivAt.isBigO_sub.exists_pos
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp hb.bound
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall 0
  have hlim : Tendsto (fun r : ℝ => r*R) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using
      ((show Tendsto (fun r => r) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const R)
  have he := hlim.eventually (gt_mem_nhds hε)
  have hi : Integrable (fun y => (C * ‖y‖) * ‖φ y‖) :=
    ((continuous_const.mul continuous_norm).mul hφ.norm).integrable_of_hasCompactSupport
      hk.norm.mul_left
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · apply Eventually.of_forall
    intro r
    have huc := hu.continuous
    exact (show Continuous (fun y => difference u x r y * φ y) by
      unfold difference
      fun_prop).aestronglyMeasurable
  · filter_upwards [he,self_mem_nhdsWithin] with r hr hr'
    have hrs : 0 < r := hr'
    refine ae_of_all _ fun y => ?_
    rw [norm_mul]
    by_cases hy : φ y = 0
    · simp [hy]
    have hy' : ‖y‖ ≤ R :=
      mem_closedBall_zero_iff.mp (hR (subset_tsupport φ hy))
    have hxy : dist (x + r • y) x < ε := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hrs.le]
      exact (mul_le_mul_of_nonneg_left hy' hrs.le).trans_lt hr
    have hm := hsmall hxy
    simp only [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hrs.le] at hm
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [difference, norm_mul, norm_inv, Real.norm_of_nonneg hrs.le, inv_mul_le_iff₀ hrs]
    exact hm.trans_eq (mul_left_comm C r _)
  · refine ae_of_all _ fun y => ?_
    have ht := ((hu x).hasFDerivAt.hasLineDerivAt y).tendsto_slope_zero
    exact (ht.mono_left (nhdsGT_le_nhdsNE _)).mul_const (φ y)

theorem linear_test (L : Space d →L[ℝ] ℝ) (i : Fin d) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (h1 : (∫ y, φ y) = 1) :
    -(∫ y, L y * D i φ y) = L (e i) := by
  have he := (smooth_weak_gradient (u := L) L.contDiff).parts i φ hφ hk
  rw [← he]
  have hD (v : Space d) : gradientOf L v i = L (e i) := by
    change fderiv ℝ L v (e i) = _
    rw [L.hasFDerivAt.fderiv]
  simp_rw [hD, integral_const_mul, h1, mul_one]

theorem weak_limit (h : WeakGradient u G) (hu : Differentiable ℝ u) (x : Space d)
    (i : Fin d) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (h1 : (∫ y, φ y) = 1) :
    Tendsto (fun r : ℝ => ∫ y, G (x+r • y) i * φ y) (𝓝[>] 0) (𝓝 (D i u x)) := by
  have hl := (difference_limit hu x (smooth_D i hφ).continuous
    (show HasCompactSupport (D i φ) from hk.fderiv_apply ℝ _)).neg
  rw [linear_test _ i hφ hk h1] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (zoom_parts h hu.continuous x hr i hφ hk).symm

end
end Landau.Velocity.ArticleFlow
