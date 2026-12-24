module

public import SemanticAudit.LinearTests

@[expose] public section

/-! Reserving a positive isotropic variance without changing the original equation. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {ν : Curve d} {M : ℝ → Fin d → ℝ}
  {μ : Measure (Space d)} {φ : Space d → ℝ} {x : Space d} {r s t b C : ℝ}


/-- A small isotropic part can be taken out of all the prescribed
diffusivities. Absolute continuity is needed only at the starting time. -/
structure Reserve (μ : Measure (Space d)) (κ : ℝ) : Prop where
  pos : 0 < κ
  lt_one : κ < 1
  lower : ∀ i, κ ≤ diffusivity μ i

theorem reserve_exists (hd : 2 ≤ d) (h : Standard μ) (ha : μ ≪ volume) :
    ∃ κ, Reserve μ κ := by
  have hm : ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ i, v < diffusivity μ i :=
    eventually_all.mpr fun i => (eventually_lt_nhds
      (h.diffusivity_pos i hd ha)).filter_mono nhdsWithin_le_nhds
  obtain ⟨κ, hk, hi⟩ := ((show ∀ᶠ v in 𝓝[>] (0:ℝ), v ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and hm).exists
  exact ⟨κ, hk.1, hk.2, fun i => (hi i).le⟩

def shrink (κ : ℝ) := Real.sqrt (1-κ)
def lost (κ t : ℝ) := κ * (1 - Real.exp (-2*t))
def residual (μ : Measure (Space d)) (κ t : ℝ) (i : Fin d) :=
  (prescribed μ t i - κ) / (1-κ)

def start (μ : Measure (Space d)) (κ : ℝ) :=
  μ.map (fun x : Space d => (shrink κ)⁻¹ • x)

variable {κ : ℝ}

theorem shrink_pos (hk : Reserve μ κ) : 0 < shrink κ :=
  Real.sqrt_pos.mpr (sub_pos.mpr hk.lt_one)

theorem shrink_sq (hk : Reserve μ κ) : shrink κ ^ 2 = 1 - κ :=
  Real.sq_sqrt (sub_nonneg.mpr hk.lt_one.le)

theorem lost_pos (hk : 0 < κ) (ht : 0 < t) : 0 < lost κ t :=
  mul_pos hk (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem lost_nonneg (hk : 0 < κ) (ht : 0 ≤ t) : 0 ≤ lost κ t :=
  mul_nonneg hk.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

theorem prescribed_at (h : MomentFlow ν) (ht : 0 ≤ t) :
    diffusivity (ν t) = prescribed (ν 0) t := by
  funext i
  have hq := (order_pos h.dim).ne'
  unfold prescribed diffusivity diagonal
  rw [h.toNormalizedWeak.toWeak.covariance_formula (h.normal 0 le_rfl).normalized ht,
    ite_eq_left rfl]
  unfold order at *
  field_simp
  ring

theorem residual_cont (μ : Measure (Space d)) (κ : ℝ) (i : Fin d) :
    Continuous (fun u => residual μ κ u i) :=
  ((prescribed_cont μ i).sub continuous_const).div_const _

theorem residual_allowed (hd : 2 ≤ d) (h : Standard μ) (hk : Reserve μ κ) (ht : 0 ≤ t) :
    Allowed (residual μ κ t) := by
  have h₁ := sub_pos.mpr hk.lt_one
  constructor
  · intro i
    refine div_nonneg ?_ h₁.le
    unfold prescribed
    nlinarith only [mul_nonneg (thermalFactor_pos d t).le (sub_nonneg.mpr (hk.lower i)),
      mul_nonneg (sub_nonneg.mpr (thermalFactor_le hd ht)) h₁.le]
  · simp only [residual, ← Finset.sum_div, Finset.sum_sub_distrib,
      (h.prescribed_allowed hd ht).trace, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [div_eq_iff h₁.ne']
    ring

theorem start_prob (μ : Measure (Space d)) [IsProbabilityMeasure μ] (κ : ℝ) :
    IsProbabilityMeasure (start μ κ) :=
  (Measure.isProbabilityMeasure_map_iff
    (show Continuous (fun x : Space d => (shrink κ)⁻¹ • x) by fun_prop).aemeasurable).mpr
      inferInstance

theorem start_second (h : Standard μ) (κ : ℝ) : SecondMoments (start μ κ) := by
  let _ := h.prob
  have hc : Continuous (fun x : Space d => (shrink κ)⁻¹ • x) := by fun_prop
  refine Walk.moments_of_weight ((integrable_map_measure Walk.weight_cont.aestronglyMeasurable
    hc.aemeasurable).mpr ?_)
  simp only [Function.comp_def, Walk.weight, r2_smul]
  exact (integrable_const _).add (h.total.integrable.const_mul _)

theorem residual_solution (hd : 2 ≤ d) (h : Standard μ) (hk : Reserve μ κ) :
    ∃ ξ : Curve d, LinearLaw (residual μ κ) ξ ∧ ξ 0 = start μ κ := by
  have : NeZero d := ⟨by omega⟩
  let _ := h.prob
  let _ := start_prob μ κ
  have hc := residual_cont μ κ
  have ha := fun u hu => residual_allowed hd h hk (t := u) hu
  let S := Walk.maxwellSystem (residual μ κ) hc
  refine ⟨S.curve (start μ κ) 1, ?_, S.curve_zero _⟩
  exact (Walk.maxwell_control hd hc ha).linearLaw (start_second h κ) zero_lt_one hd
    (fun _ ht _ hφ => Walk.maxwell_op hd _ (ha _ ht) hφ)

theorem initial_convolution (hk : Reserve μ κ) (r s : ℝ) :
    mix (start μ κ) (r * shrink κ) s = mix μ r s := by
  funext x
  rw [mix, start, integral_map
    (show Continuous (fun x : Space d => (shrink κ)⁻¹ • x) by fun_prop).aemeasurable
    (smooth_kernel_right _ _ _).continuous.aestronglyMeasurable]
  simp only [kernel, mul_smul, smul_inv_smul₀ (shrink_pos hk).ne']
  rfl

/-- Auxiliary regularizers will always have strictly positive variance s. -/
def spread (κ r s t : ℝ) := s + r^2 * lost κ t
def speed (κ r t : ℝ) := r^2 * (κ * (2 * Real.exp (-2 * t)))

theorem spread_pos (hκ : 0 < κ) (r : ℝ) (hs : 0 < s) (ht : 0 ≤ t) :
    0 < spread κ r s t :=
  add_pos_of_pos_of_nonneg hs (mul_nonneg (sq_nonneg _) (lost_nonneg hκ ht))

theorem spread_deriv (κ r s t : ℝ) :
    HasDerivAt (spread κ r s) (speed κ r t) t := by
  have h := (((((hasDerivAt_id' t).const_mul (-2)).exp.const_sub 1).const_mul κ).const_mul
    (r^2)).const_add s
  apply HasDerivAt.congr_deriv h
  unfold speed
  ring

theorem effective (h : MomentFlow ν) (hk : Reserve (ν 0) κ) (ht : 0 ≤ t)
    (r s : ℝ) (i : Fin d) :
    smoothedCoeff (residual (ν 0) κ t) (r*shrink κ) (spread κ r s t) i +
      speed κ r t * (1/2) = flowCoeff ν r s t i := by
  have hκ := (sub_pos.mpr hk.lt_one).ne'
  rw [flowCoeff, prescribed_at h ht, smoothedCoeff, smoothedCoeff, mul_pow, shrink_sq hk]
  unfold residual spread lost speed
  field_simp
  ring

end
end Landau.Velocity.ArticleFlow
