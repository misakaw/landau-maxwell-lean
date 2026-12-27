module
public import Sharp.TagHeat27
public import Sharp.TagLinear
public import Sharp.TagHeatTaylor27

@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {d : ℕ} {ν : Curve d} {M N : ℝ → Fin d → ℝ}
  {φ : Space d → ℝ} {t : ℝ}

/-- The compact-test classical derivative extracted from a `LinearLaw`.
This is the fixed-test input used by the Gaussian kernel differentiation. -/
theorem tagLinear_fixedTest_deriv (h : LinearLaw M ν)
    (hM : ∀ i, Continuous (fun s => M s i))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : 0 < t) :
    HasDerivAt (fun s => pairing (ν s) φ)
      (pairing (ν t) (Landau.Velocity.backward (M t) φ)) t := by
  have hp : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s) := h.prob
  have hcont : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f →
      ContinuousOn (fun s => pairing (ν s) f) (Ici 0) := h.cont
  have hrhs : ContinuousOn (fun s => pairing (ν s) (Landau.Velocity.backward (M s) φ)) (Ioi 0) :=
    (tag_rhs_cont hφ hc hM hp hcont).mono Ioi_subset_Ici_self
  exact (h.equation φ hφ hc).classical (h.cont φ hφ.continuous hc) hrhs ht

/-- Kernel-side operator identity: the residual evolution of the Gaussian
kernel plus its changing variance equals the prescribed Maxwell generator. -/
theorem tagHeat_kernel_generator27 (hd : 2 ≤ d) (μ : Measure (Space d)) (δ t : ℝ)
    (hb : 0 < bandClock d δ t) (x y : Space d) :
    Landau.Velocity.backward (tagResidual μ δ t) (kernel 1 (bandClock d δ t) x) y +
      (deriv (bandClock d δ) t / 2) *
        (∑ i, D i (D i (fun z => kernel 1 (bandClock d δ t) z y)) x) =
      generator (weights (prescribed μ t) (order d))
        (fun z => kernel 1 (bandClock d δ t) z y) x :=
  tagHeat_kernel_generator hd μ δ t hb x y

/-! The main moving-test lemma.  The fixed part is differentiated by the
linear law, while the translated test contributes its spatial derivative.
The proof uses uniform convergence of translation quotients and only the
probability bound on each time slice. -/

set_option linter.style.haveILetI false in
theorem tag_moving_translate_deriv (h : LinearLaw M ν)
    (hM : ∀ i, Continuous (fun s => M s i))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {w : ℝ → Space d} {w' : Space d} (hw : HasDerivAt w w' t) (ht : 0 < t) :
    HasDerivAt
      (fun s => pairing (ν s) (fun x => φ (x + w s)))
    (pairing (ν t) (fun x => Landau.Velocity.backward (M t) (fun y => φ (y + w t)) x +
        ∑ i, w' i * D i φ (x + w t))) t := by
  let fixed : Space d → ℝ := fun x => φ (x + w t)
  let movingSlope : ℝ → Space d → ℝ := fun s x =>
    (φ (x + w s) - φ (x + w t)) / (s - t)
  let movingLimit : Space d → ℝ := fun x =>
    ∑ i, w' i * D i φ (x + w t)
  have hfixed_smooth : ContDiff ℝ ∞ fixed := by
    dsimp [fixed]
    fun_prop
  have hfixed_compact : HasCompactSupport fixed := by
    dsimp [fixed]
    exact hc.comp_homeomorph (Homeomorph.addRight (w t))
  have hfixed_cont : Continuous fixed := hfixed_smooth.continuous
  have hlimit_cont : Continuous movingLimit := by
    dsimp [movingLimit]
    fun_prop
  have hlimit_compact : HasCompactSupport movingLimit := by
    dsimp [movingLimit]
    apply compact_sum Finset.univ
    intro i
    have hci : HasCompactSupport (fun x => D i φ (x + w t)) := by
      exact (hc.fderiv_apply ℝ (e i)).comp_homeomorph (Homeomorph.addRight (w t))
    have hterm := hci.smul_left (f := fun _ => w' i)
    change HasCompactSupport (fun x => w' i • D i φ (x + w t)) at hterm
    simpa only [smul_eq_mul] using hterm
  have hmove_smooth (s : ℝ) : ContDiff ℝ ∞ (movingSlope s) := by
    dsimp [movingSlope]
    fun_prop
  have hmove_compact (s : ℝ) : HasCompactSupport (movingSlope s) := by
    dsimp [movingSlope]
    have hdiff := (hc.comp_homeomorph (Homeomorph.addRight (w s))).sub
      (hc.comp_homeomorph (Homeomorph.addRight (w t)))
    have hscaled := hdiff.mul_right (f' := fun _ => (s - t)⁻¹)
    change HasCompactSupport
      (fun x => (φ (x + w s) - φ (x + w t)) * (s-t)⁻¹) at hscaled
    simpa only [div_eq_mul_inv] using hscaled
  have hlin := tagLinear_fixedTest_deriv h hM hfixed_smooth hfixed_compact ht
  have hU : TendstoUniformly movingSlope movingLimit (𝓝[≠] t) := by
    simpa only [movingSlope, movingLimit, fixed] using tag_uniform_translation hφ hc hw
  have hlimit_pair_cont : ContinuousOn
      (fun s => pairing (ν s) movingLimit) (Ici 0) :=
    h.cont movingLimit hlimit_cont hlimit_compact
  have hlimit_pair_at : Tendsto (fun s => pairing (ν s) movingLimit)
      (𝓝[≠] t) (𝓝 (pairing (ν t) movingLimit)) :=
    (hlimit_pair_cont.continuousAt (Ici_mem_nhds ht)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {t}ᶜ))
  have hpair_move : Tendsto (fun s => pairing (ν s) (movingSlope s))
      (𝓝[≠] t) (𝓝 (pairing (ν t) movingLimit)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have hu := (Metric.tendstoUniformly_iff.mp hU) (ε / 2) hε2
    filter_upwards [hu, hlimit_pair_at.eventually (Metric.ball_mem_nhds _ hε2),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hus hconts hs
    have hs' : 0 < s := hs
    haveI : IsProbabilityMeasure (ν s) := h.prob s hs'.le
    have hdiff : |pairing (ν s) (movingSlope s) -
        pairing (ν s) movingLimit| ≤ ε / 2 := by
      apply Landau.Velocity.Walk.pairing_diff
      · exact (hmove_smooth s).continuous
      · exact hmove_compact s
      · exact hlimit_cont
      · exact hlimit_compact
      intro x
      have hx := hus x
      simpa only [Real.dist_eq, abs_sub_comm] using hx.le
    have hconts' : |pairing (ν s) movingLimit -
        pairing (ν t) movingLimit| < ε / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hconts
    have htri := abs_sub_le (pairing (ν s) (movingSlope s))
      (pairing (ν s) movingLimit) (pairing (ν t) movingLimit)
    have hfin : |pairing (ν s) (movingSlope s) - pairing (ν t) movingLimit| < ε := by
      linarith
    simpa only [Real.dist_eq] using hfin
  have hchange : HasDerivAt
      (fun s => pairing (ν s) (fun x => φ (x + w s)) - pairing (ν s) fixed)
      (pairing (ν t) movingLimit) t := by
    apply (hasDerivAt_iff_tendsto_slope).2
    have hEq : ∀ᶠ s in 𝓝[≠] t,
        slope (fun r => pairing (ν r) (fun x => φ (x + w r)) -
          pairing (ν r) fixed) t s = pairing (ν s) (movingSlope s) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hst hspos
      have hne : s - t ≠ 0 := sub_ne_zero.mpr (show s ≠ t from hst)
      have hsp : 0 < s := hspos
      haveI : IsProbabilityMeasure (ν s) := h.prob s hsp.le
      have hsInt : Integrable (fun x => φ (x + w s)) (ν s) :=
        ((hφ.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
          (hc.comp_homeomorph (Homeomorph.addRight (w s))))
      have htInt : Integrable fixed (ν s) := hfixed_cont.integrable_of_hasCompactSupport hfixed_compact
      have hsub := integral_sub hsInt htInt
      calc
        slope (fun r => pairing (ν r) (fun x => φ (x + w r)) - pairing (ν r) fixed) t s
            = (s-t)⁻¹ • (∫ x, φ (x + w s) ∂ν s - ∫ x, φ (x + w t) ∂ν s) := by
                simp only [slope, fixed, pairing, sub_self, vsub_eq_sub, sub_zero]
        _ = (s-t)⁻¹ • ∫ x, φ (x + w s) - φ (x + w t) ∂ν s := by
              rw [← hsub]
        _ = ∫ x, (φ (x + w s) - φ (x + w t)) / (s-t) ∂ν s := by
              rw [smul_eq_mul, integral_div]
              simp [div_eq_mul_inv, mul_comm]
        _ = pairing (ν s) (movingSlope s) := by rfl
    exact Tendsto.congr' (hEq.mono fun _ hs => hs.symm) hpair_move
  have hsum := hlin.add hchange
  haveI : IsProbabilityMeasure (ν t) := h.prob t ht.le
  have hback_cont : Continuous (Landau.Velocity.backward (M t) fixed) :=
    (smooth_backward (M t) hfixed_smooth).continuous
  have hback_compact : HasCompactSupport (Landau.Velocity.backward (M t) fixed) :=
    compact_backward (M t) hfixed_compact
  have hintback : Integrable (Landau.Velocity.backward (M t) fixed) (ν t) :=
    hback_cont.integrable_of_hasCompactSupport hback_compact
  have hintmove : Integrable movingLimit (ν t) :=
    hlimit_cont.integrable_of_hasCompactSupport hlimit_compact
  have hpair_add : pairing (ν t) (Landau.Velocity.backward (M t) fixed + movingLimit) =
      pairing (ν t) (Landau.Velocity.backward (M t) fixed) +
        pairing (ν t) movingLimit := by
    unfold pairing
    exact integral_add hintback hintmove
  have hfun : (fun s => pairing (ν s) (fun x => φ (x + w s))) =
      (fun s => pairing (ν s) fixed) +
        (fun s => pairing (ν s) (fun x => φ (x + w s)) - pairing (ν s) fixed) := by
    funext s
    change pairing (ν s) (fun x => φ (x + w s)) =
      pairing (ν s) fixed +
        (pairing (ν s) (fun x => φ (x + w s)) - pairing (ν s) fixed)
    ring
  rw [← hpair_add] at hsum
  rw [← hfun] at hsum
  exact hsum

theorem tag_heat_sample_deriv [NeZero d] (μ : Measure (Space d)) (δ : ℝ)
    (hμ : Standard μ) (hd : 2 ≤ d)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ i, δ ≤ diffusivity μ i) (z : Space d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s => pairing (tagResidualCurve μ δ z s)
        (fun x => φ (x + Real.sqrt (bandClock d δ s) • z)))
      (pairing (tagResidualCurve μ δ z t) (fun x =>
        Landau.Velocity.backward (tagResidual μ δ t)
          (fun y => φ (y + Real.sqrt (bandClock d δ t) • z)) x +
        ∑ i, (deriv (bandClock d δ) t /
          (2 * Real.sqrt (bandClock d δ t)) * z i) *
            D i φ (x + Real.sqrt (bandClock d δ t) • z))) t := by
  have hlin : LinearLaw (tagResidual μ δ) (tagResidualCurve μ δ z) :=
    tagResidualSystem_linear_solution hμ hd hδ0 hδ z
  have hbpos : 0 < bandClock d δ t := bandClock_pos_of_pos hd hδ0 hδ1 ht
  have hbderiv := bandClock_hasDerivAt hd (δ := δ) t
  have hroot : HasDerivAt (fun s => Real.sqrt (bandClock d δ s))
      (deriv (bandClock d δ) t / (2 * Real.sqrt (bandClock d δ t))) t := by
    simpa only [← hbderiv.deriv] using hbderiv.sqrt hbpos.ne'
  have hw : HasDerivAt
      (fun s => Real.sqrt (bandClock d δ s) • z)
      ((deriv (bandClock d δ) t / (2 * Real.sqrt (bandClock d δ t))) • z) t :=
    hroot.smul_const z
  exact tag_moving_translate_deriv hlin (tagResidual_cont μ δ) hφ hc hw ht

#print axioms tagLinear_fixedTest_deriv
#print axioms tagHeat_kernel_generator27
#print axioms tag_moving_translate_deriv
#print axioms tag_heat_sample_deriv

end
end Landau.Sharp
