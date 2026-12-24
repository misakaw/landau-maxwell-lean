module

public import Landau.WeakChannels
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Strong L² continuity of translations and differentiation on test functions. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ContDiff Pointwise RealInnerProductSpace SchwartzMap ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {u φ : Space d → ℝ} {g : VelocityL2 d} (i : Fin d)

def translateL2 (g : VelocityL2 d) (s : ℝ) : VelocityL2 d :=
  Lp.compMeasurePreserving _ (measurePreserving_add_right volume (s • e i)) g

theorem translateL2_ae (h : g =ᵐ[volume] u) (s : ℝ) :
    translateL2 i g s =ᵐ[volume] fun x => u (x + s • e i) := by
  have hp := measurePreserving_add_right volume (s • e i)
  exact (Lp.coeFn_compMeasurePreserving g hp).trans (hp.quasiMeasurePreserving.ae_eq_comp h)

@[simp] theorem translateL2_zero (g : VelocityL2 d) : translateL2 i g 0 = g := by
  apply Lp.ext
  simpa only [zero_smul,add_zero] using translateL2_ae i (g := g) .rfl 0

theorem continuous_translateL2 (g : VelocityL2 d) : Continuous (translateL2 i g) := by
  let f : ℝ → C(Space d, Space d) := fun s => ⟨fun x => x + s • e i, by fun_prop⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add (continuous_fst.smul continuous_const)
  exact (continuous_const (y := g)).compMeasurePreservingLp hf
    (fun s => measurePreserving_add_right volume (s • e i)) (by norm_num)

theorem translateL2_inner (g h : VelocityL2 d) (s : ℝ) :
    ⟪translateL2 i g s,translateL2 i h s⟫ = ⟪g,h⟫ := by
  rw [L2.inner_def,L2.inner_def,← integral_add_right_eq_self
    (fun x => ⟪g x,h x⟫) (s • e i)]
  exact integral_congr_ae ((translateL2_ae i (g := g) .rfl s).and
    (translateL2_ae i (g := h) .rfl s) |>.mono fun _ hx => congrArg₂ _ hx.1 hx.2)

def shiftedTest (φ : Space d → ℝ) (s : ℝ) (x : Space d) := φ (x-s • e i)

theorem shiftedTest.compact (hc : HasCompactSupport φ) (s : ℝ) :
    HasCompactSupport (shiftedTest i φ s) := hc.comp_homeomorph (Homeomorph.subRight _)

theorem shiftedTest.smooth (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    ContDiff ℝ ∞ (shiftedTest i φ s) := hφ.comp (contDiff_id.sub contDiff_const)

theorem shiftedTest.D_eq (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (x : Space d) :
    D i (shiftedTest i φ s) x = shiftedTest i (D i φ) s x := by
  have hh := ((hφ.differentiable (by simp) (x-s • e i)).hasFDerivAt).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (s • e i))
  change fderiv ℝ (φ ∘ fun y => id y - s • e i) x (e i) = _
  rw [hh.fderiv]
  rfl

theorem shiftedTest.derivative (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (x : Space d) :
    HasDerivAt (fun t => shiftedTest i φ t x) (-shiftedTest i (D i φ) s x) s := by
  have hh := ((hφ.differentiable (by simp) (x-s • e i)).hasFDerivAt).comp_hasDerivAt s
    (((hasDerivAt_id' s).smul_const (e i)).const_sub x)
  rw [one_smul,map_neg] at hh
  exact hh

theorem shiftedTest.majorant (hu : LocallyIntegrable u volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (s : ℝ) :
    ∃ b : Space d → ℝ, Integrable b ∧ ∀ x, ∀ t ∈ Icc (s-1) (s+1),
      ‖u x * -shiftedTest i (D i φ) t x‖ ≤ b x := by
  have hc' : HasCompactSupport (D i φ) := hc.fderiv_apply ℝ _
  obtain ⟨C,hC⟩ := hc'.exists_bound_of_continuous (smooth_D i hφ).continuous
  let K := tsupport (D i φ) + (fun t : ℝ => t • e i) '' Icc (s-1) (s+1)
  have hk : IsCompact K :=
    IsCompact.add hc' (isCompact_Icc.image (continuous_id.smul continuous_const))
  refine ⟨K.indicator (fun x => ‖u x‖ * C),
    IntegrableOn.integrable_indicator ((hu.integrableOn_isCompact hk).norm.mul_const C) hk.measurableSet,
    fun x t ht => ?_⟩
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hzero : shiftedTest i (D i φ) t x = 0 := by
    by_contra hn
    exact hx ⟨x-t • e i,subset_tsupport _ hn,t • e i,⟨t,ht,rfl⟩,sub_add_cancel _ _⟩
  rw [indicator_of_notMem hx,hzero,neg_zero,mul_zero,norm_zero]

theorem shiftedTest.integral_diff (hu : LocallyIntegrable u volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (s : ℝ) :
    HasDerivAt (fun t => ∫ x, u x * shiftedTest i φ t x)
      (-(∫ x, u x * shiftedTest i (D i φ) s x)) s := by
  obtain ⟨b,hb,hb'⟩ := majorant i hu hφ hc s
  have hi (t : ℝ) : Integrable (fun x => u x * shiftedTest i φ t x) :=
    hu.integrable_smul_right_of_hasCompactSupport (smooth i hφ t).continuous (compact i hc t)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => u x * shiftedTest i φ t x)
    (F' := fun t x => u x * -shiftedTest i (D i φ) t x) (x₀ := s)
    (Icc_mem_nhds (sub_lt_self s zero_lt_one) (lt_add_one s))
    (.of_forall fun t => (hi t).aestronglyMeasurable) (hi s)
    (hu.aestronglyMeasurable.mul
      (smooth i (smooth_D i hφ) s).continuous.neg.aestronglyMeasurable)
    (ae_of_all _ hb') hb (ae_of_all _ fun x t _ => (derivative i hφ t x).const_mul (u x))
  simpa only [mul_neg,integral_neg] using hd.2

end
end Landau.Velocity
