module
public import Sharp.SliceContinue
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

open Landau.Dynamics

/-- The same continuation works at every proposed upper bound above
the short-time constant. -/
theorem slice_continue_above {d : ℕ} {ν : Curve d} {a b : ℝ}
    (hv : MomentFlow ν) (ha : 0 < a) (hab : a ≤ b)
    {K : ℝ} (hK : (d:ℝ)+1 ≤ K) (hi : ScaledD ν a ≤ K)
    (hc : ∀ x ∈ Icc a b, ∀ n,
      Regular (flowLog ν (regR n) (regS n) x) →
        sliceCost ν n x ≤ 1+1/(d:ℝ)) :
    ScaledD ν b ≤ K := by
  have hd := hv.dim
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : 0 < b := ha.trans_le hab
  by_contra hnot
  have hgap : 0 < ScaledD ν b - K := sub_pos.mpr (lt_of_not_ge hnot)
  let ε := (ScaledD ν b - K)/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let C := K+ε
  have hstartLim : scale a * (ScaledD ν a-C) < 0 := by
    have hs := (scale_range ha).1
    dsimp [C, ε]
    nlinarith [mul_pos hs hε, hi]
  have hstartEventually : ∀ᶠ n : ℕ in atTop,
      scaledGap C (along (flowCoeff ν (regR n) (regS n))
        (flowLog ν (regR n) (regS n))) a ≤ 0 := by
    filter_upwards [(scaled_limit hv ha C).eventually (Iio_mem_nhds hstartLim)]
      with n hn
    exact hn.le
  have hterminalEventually : ∀ᶠ n : ℕ in atTop,
      scaledGap C (along (flowCoeff ν (regR n) (regS n))
        (flowLog ν (regR n) (regS n))) b ≤ 0 := by
    filter_upwards [hstartEventually] with n hn
    let M := flowCoeff ν (regR n) (regS n)
    let U := flowLog ν (regR n) (regS n)
    have hf := hv.smoothed (b := b) (rescaling_reg n) ha.le
    have hrate := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hf.rate_integrable hab)
    apply positive_scaled hab (along M U) (rate M U) hrate
      (fun x hx => hf.balance hx) hn
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [hf.regular_ae hab,
      (volume.restrict (Icc a b)).ae_ne a,
      (volume.restrict (Icc a b)).ae_ne b,
      ae_restrict_mem measurableSet_Icc] with x hreg hxa hxb hx hpos
    have hx0 : 0 < x := ha.trans_le hx.1
    have hscale := (scale_range hx0).1
    have hvalue : (d:ℝ)+1 < sliceValue ν n x := by
      have hprod : C < (Real.exp (2*x)-1)*along M U x := by
        have hgap' : 0 < (Real.exp (2*x)-1)*along M U x-C := by
          by_contra hnot
          have hle : (Real.exp (2*x)-1)*along M U x-C ≤ 0 := le_of_not_gt hnot
          exact (not_lt_of_ge
            (mul_nonpos_of_nonneg_of_nonpos hscale.le hle)) (by simpa [scaledGap] using hpos)
        linarith
      dsimp [sliceValue, M, U]
      dsimp [C] at hprod
      linarith
    have hsquare : 1/(d:ℝ) ≤ (sliceValue ν n x-(d:ℝ))^2/(d:ℝ) := by
      have hsq : 1 ≤ (sliceValue ν n x-(d:ℝ))^2 := by
        nlinarith [sq_nonneg (sliceValue ν n x-(d:ℝ)-1)]
      exact (div_le_div_of_nonneg_right hsq hp.le)
    have hcost := hc x hx n hreg
    unfold sliceCost sliceValue at hcost hsquare hvalue
    dsimp [M, U] at hcost hsquare hvalue ⊢
    linarith
  have hlim := le_of_tendsto (scaled_limit hv hb C) hterminalEventually
  have hbound : ScaledD ν b ≤ C := by
    apply le_of_not_gt
    intro hgt
    exact (not_lt_of_ge hlim) (mul_pos (scale_range hb).1 (sub_pos.mpr hgt))
  dsimp [C, ε] at hbound
  linarith

end
end Landau.Sharp
