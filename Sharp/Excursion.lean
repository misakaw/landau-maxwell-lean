module

public import Sharp.IntegratedScale
public import Sharp.MaxInfo

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- A positive excursion of the scaled gap cannot rise: the source bound is
needed only where the gap is positive. -/
theorem positive_scaled {a b C : ℝ} (hab : a ≤ b) (y g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hbal : ∀ x ∈ Icc a b, y x - y a = ∫ t in a..x, g t)
    (hstart : scaledGap C y a ≤ 0)
    (hstat : ∀ᵐ x : ℝ, x ∈ Icc a b → 0 < scaledGap C y x →
      2*(Real.exp (2*x)-1)*y x + (Real.exp (2*x)-1)^2 * (y x + g x/2) ≤ C) :
    scaledGap C y b ≤ 0 := by
  obtain ⟨hy, hderiv⟩ := balance_derivative hab y g hg hbal
  have hZac := scaledGap_ac (C := C) hy
  let Z := scaledGap C y
  let H : ℝ → ℝ := fun x => max 0 (Z x)
  have hHac : AbsolutelyContinuousOnInterval H a b := by
    have hLip : LipschitzWith 1 (fun x : ℝ => |x|) := by
      apply LipschitzWith.mk_one
      intro x z
      rw [Real.dist_eq]
      exact abs_abs_sub_abs_le x z
    have habs : AbsolutelyContinuousOnInterval (fun x => |Z x|) a b :=
      hLip.comp_absolutelyContinuousOnInterval hZac
    have hsum : AbsolutelyContinuousOnInterval
        (fun x => Z x + |Z x|) a b := hZac.add habs
    have hhalf := hsum.const_mul (1/2)
    apply hhalf.congr
    intro x hx
    change (1/2) * (Z x + |Z x|) = H x
    dsimp [H]
    rcases le_total 0 (Z x) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]
      ring
    · rw [max_eq_left h, abs_of_nonpos h]
      ring
  have hHnonneg (x : ℝ) : 0 ≤ H x := le_max_left _ _
  have hHstart : H a = 0 := by
    dsimp [H, Z]
    rw [max_eq_left hstart]
  have hHderiv : ∀ᵐ x : ℝ, x ∈ Icc a b → deriv H x ≤ 0 := by
    filter_upwards [hHac.ae_differentiableAt, hZac.ae_differentiableAt,
      hy.ae_differentiableAt, hderiv, hstat, (volume.ae_ne a), (volume.ae_ne b)]
      with x hHd hZd hyx hgd hs hxa hxb hx
    have hxIoo : x ∈ Ioo a b := by
      exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
    have hnhds : uIcc a b ∈ 𝓝 x := by
      rw [uIcc_of_le hab]
      exact Icc_mem_nhds hxIoo.1 hxIoo.2
    have hHd' : HasDerivAt H (deriv H x) x := (hHd (by simpa [uIcc_of_le hab] using hx)).hasDerivAt
    have hZd' : HasDerivAt Z (deriv Z x) x := (hZd (by simpa [uIcc_of_le hab] using hx)).hasDerivAt
    by_cases hpos : 0 < Z x
    · have hcont := hZac.continuousOn.continuousAt hnhds
      have hnear : ∀ᶠ z in 𝓝 x, 0 < Z z :=
        hcont.eventually (isOpen_Ioi.mem_nhds hpos)
      have heq : H =ᶠ[𝓝 x] Z := by
        filter_upwards [hnear] with z hz
        simp [H, max_eq_right hz.le]
      have hEqDeriv : HasDerivAt H (deriv Z x) x := hZd'.congr_of_eventuallyEq heq
      have heqderiv : deriv H x = deriv Z x := hEqDeriv.deriv
      have hy' : HasDerivAt y (g x) x := by
        have hdy := (hyx (by simpa [uIcc_of_le hab] using hx)).hasDerivAt
        convert hdy using 1
        exact (hgd hx).symm
      rw [heqderiv, (scaledGap_derivative (C := C) hy').deriv]
      have hstat' := hs hx hpos
      have hfactor : 0 ≤ 2 * Real.exp (-2*x) := by positivity
      have hinner : 2*(Real.exp (2*x)-1)*y x - C +
          (Real.exp (2*x)-1)^2 * (y x + g x/2) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hfactor hinner
    · have hnonpos : Z x ≤ 0 := le_of_not_gt hpos
      have hmin : IsLocalMin H x := by
        refine Filter.Eventually.of_forall ?_
        intro z
        change H x ≤ H z
        simp [H, hnonpos]
      have hz := hmin.hasDerivAt_eq_zero hHd'
      exact hz ▸ le_rfl
  have hnonpos : 0 ≤ ∫ x in a..b, -deriv H x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hHderiv] with x hx hxI
    exact neg_nonneg.mpr (hx hxI)
  rw [intervalIntegral.integral_neg, hHac.integral_deriv_eq_sub] at hnonpos
  have hHb : H b ≤ 0 := by rw [← hHstart]; linarith
  exact (le_max_right 0 (Z b)).trans hHb

end
end Landau.Sharp
