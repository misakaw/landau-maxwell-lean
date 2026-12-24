module

public import Landau.TestTranslations

@[expose] public section

/-!
# The weak gradient generates the translation group

The vector-valued fundamental theorem is proved by testing in L²
against compactly supported smooth functions. This avoids assuming an
approximation in the graph norm or a smooth representative of the root.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ContDiff RealInnerProductSpace SchwartzMap ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {u w : Space d → ℝ} {G H : VectorField d}
  {g v : VelocityL2 d} (i : Fin d)

theorem compact_ext_L2 (he : ∀ φ : VelocityTest d, HasCompactSupport ⇑φ →
    ⟪testL2 φ,g⟫ = ⟪testL2 φ,v⟫) : g = v := by
  apply Lp.ext
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable (by norm_num))
    ((Lp.memLp v).locallyIntegrable (by norm_num)) ?_
  intro φ hφ hc
  have hh := he (hc.toSchwartzMap hφ) hc
  rw [real_inner_comm,real_inner_comm v _,test_inner_integral (g := g) .rfl,
    test_inner_integral (g := v) .rfl] at hh
  simp only [smul_eq_mul,mul_comm (φ _)]
  exact hh

theorem translated_inner_eq (he : g =ᵐ[volume] u) (φ : VelocityTest d) (s : ℝ) :
    ⟪testL2 φ,translateL2 i g s⟫ = ∫ x, u x * shiftedTest i φ s x := by
  rw [real_inner_comm,test_inner_integral (translateL2_ae i he s),
    ← integral_add_right_eq_self (fun x => u x * shiftedTest i φ s x) (s • e i)]
  simp only [shiftedTest,add_sub_cancel_right]

theorem WeakGradient.shifted_inner_diff (h : WeakGradient u G)
    (he : g =ᵐ[volume] u) (hv : v =ᵐ[volume] fun x => G x i)
    (φ : VelocityTest d) (hc : HasCompactSupport ⇑φ) (s : ℝ) :
    HasDerivAt (fun t => ⟪testL2 φ,translateL2 i g t⟫)
      ⟪testL2 φ,translateL2 i v s⟫ s := by
  have hu := ((memLp_congr_ae he).mp (Lp.memLp g)).locallyIntegrable (by norm_num)
  have hφ := φ.smooth ⊤
  simp_rw [translated_inner_eq i he,translated_inner_eq i hv,
    h.parts i _ (shiftedTest.smooth i hφ s) (shiftedTest.compact i hc s),
    shiftedTest.D_eq i hφ]
  exact shiftedTest.integral_diff i hu hφ hc s

theorem WeakGradient.translation_balance (h : WeakGradient u G)
    (he : g =ᵐ[volume] u) (hv : v =ᵐ[volume] fun x => G x i) (t : ℝ) :
    (∫ s in (0:ℝ)..t, translateL2 i v s) = translateL2 i g t - g := by
  apply compact_ext_L2
  intro φ hc
  rw [inner_sub_right,← innerSL_apply_apply,
    ← (innerSL ℝ (testL2 φ)).intervalIntegral_comp_comm
      ((continuous_translateL2 i v).intervalIntegrable 0 t)]
  simp_rw [innerSL_apply_apply]
  have hint : Continuous (fun s => ⟪testL2 φ, translateL2 i v s⟫) :=
    continuous_const.inner (continuous_translateL2 i v)
  have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => h.shifted_inner_diff i he hv φ hc s) (hint.intervalIntegrable 0 t)
  simpa only [translateL2_zero] using hp

theorem WeakGradient.strong_derivative (h : WeakGradient u G)
    (he : g =ᵐ[volume] u) (hv : v =ᵐ[volume] fun x => G x i) :
    HasDerivAt (translateL2 i g) v 0 := by
  have hc := continuous_translateL2 i v
  have hs := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const g
  simp_rw [h.translation_balance i he hv,sub_add_cancel,translateL2_zero] at hs
  exact hs

theorem WeakGradient.integrate_by_parts (h : WeakGradient u G) (h' : WeakGradient w H)
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (hv : MemLp (fun x => G x i) 2 volume) (hz : MemLp (fun x => H x i) 2 volume) :
    (∫ x, u x * H x i) + (∫ x, G x i * w x) = 0 := by
  have ha := h.strong_derivative i hu.coeFn_toLp hv.coeFn_toLp
  have hb := h'.strong_derivative i hw.coeFn_toLp hz.coeFn_toLp
  have hd := HasDerivAt.inner ℝ ha hb
  simp_rw [translateL2_inner,translateL2_zero] at hd
  rw [(mean_inner hu hz).value,(mean_inner hv hw).value]
  exact hd.unique (hasDerivAt_const _ _)

end
end Landau.Velocity
