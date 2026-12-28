module
public import Sharp.SliceContinue
public import Sharp.ExtremeFactor
public import Sharp.PlaneAxis28
public import Sharp.NarrowCutoff
public import Sharp.ChordSmoothing
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PlaneLate

private def Q (u : ℝ) : ℝ :=
  27 - 9*u - 45*u^2 - 93*u^3 + 93*u^4 + 9*u^5 + 165*u^6 - 147*u^7

private def f (u : ℝ) : ℝ := (3 - 4*u + u^4) / 3

private theorem exp_pow_two (x : ℝ) : Real.exp x ^ 2 = Real.exp (x+x) := by
  calc
    Real.exp x ^ 2 = Real.exp x * Real.exp x := by ring
    _ = Real.exp (x+x) := (Real.exp_add x x).symm

private theorem exp_pow_four (x : ℝ) :
    Real.exp x ^ 4 = Real.exp ((x+x)+(x+x)) := by
  calc
    Real.exp x ^ 4 = (Real.exp x ^ 2) * (Real.exp x ^ 2) := by ring
    _ = Real.exp (x+x) * Real.exp (x+x) := by simp only [exp_pow_two]
    _ = Real.exp ((x+x)+(x+x)) := (Real.exp_add (x+x) (x+x)).symm

private theorem polynomial_margin {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 5/8) :
    u^2*(1-u)^2*(7*(1-u^4)-5*f u) ≤ (3/2)*f u*(1-u^4) := by
  have hQ : 0 ≤ Q u := by
    let x := 8*u/5
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 := by dsimp [x]; nlinarith
    have heq : Q u =
        27*(1-x)^7 + (10269/56)*x*(1-x)^6 +
        (231021/448)*x^2*(1-x)^5 + (2688105/3584)*x^3*(1-x)^4 +
        (2376045/4096)*x^4*(1-x)^3 +
        (49096467/229376)*x^5*(1-x)^2 +
        (8037981/262144)*x^6*(1-x) +
        (1047249/2097152)*x^7 := by
      dsimp [Q, x]
      ring
    rw [heq]
    positivity
  have hf : 0 < f u := by
    unfold f
    have h1 : 0 < 3-4*u := by nlinarith
    positivity
  have hq : 0 < 1-u^4 := by
    have hu' : u^4 < 1 := by
      calc
        u^4 ≤ (5/8)^4 := by gcongr
        _ < 1 := by norm_num
    linarith
  have hfac :
      18*((3/2)*f u*(1-u^4)-u^2*(1-u)^2*(7*(1-u^4)-5*f u)) =
        (1-u)*Q u := by
    unfold Q f
    ring
  have hmargin : 0 ≤ (3/2)*f u*(1-u^4)-u^2*(1-u)^2*(7*(1-u^4)-5*f u) := by
    nlinarith [hfac, hQ, hu]
  nlinarith [hmargin]

private theorem thermal_two_exp (t : ℝ) :
    thermalFactor 2 t = Real.exp (-2*t)^4 := by
  unfold thermalFactor
  have hrate : relaxationRate 2 = 8 := by norm_num [relaxationRate, order]
  rw [hrate]
  rw [exp_pow_four]
  congr 1
  ring

private theorem heatRatio_two (t : ℝ) :
    heatRatio 2 t = 2 * Real.exp (-2*t)^2 := by
  have hR := thermal_two_exp t
  have he : Real.exp (2*t)^2 * Real.exp (-2*t)^4 = Real.exp (-2*t)^2 := by
    rw [exp_pow_two, exp_pow_four]
    rw [← Real.exp_add]
    rw [exp_pow_two]
    apply congrArg Real.exp
    ring
  unfold heatRatio
  norm_num [order]
  rw [hR, mul_comm (Real.exp (-2*t)^4), he]
  congr 2
  ring

theorem slice_cost_cap_three_eighths {ν : Curve 2} (hv : MomentFlow ν)
    {t : ℝ} (ht : 0 < t) (hs : 3/8 ≤ scale t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t)) :
    sliceCost ν n t ≤ 3/2 := by
  have hscale : scale t = 1-Real.exp (-2*t) := by simp [scale]
  have hu0 : 0 ≤ Real.exp (-2*t) := (Real.exp_pos _).le
  have hu : Real.exp (-2*t) ≤ 5/8 := by
    rw [hscale] at hs
    linarith [hs]
  have hthermal : thermalFactor 2 t = Real.exp (-2*t)^4 := thermal_two_exp t
  have hfisher : fisherClock 2 t =
      (1-Real.exp (-2*t)) - (Real.exp (-2*t)-Real.exp (-2*t)^4)/3 := by
    rw [PlaneAxis.fisher_two]
    simp only [PlaneAxis.s, PlaneAxis.B, PlaneAxis.u, PlaneAxis.R]
    have hrate : relaxationRate 2 = 8 := by norm_num [relaxationRate, order]
    have hexp : Real.exp (-8*t) = thermalFactor 2 t := by
      unfold thermalFactor
      rw [hrate]
    rw [hexp]
    rw [← hthermal]
  have hfisher' : fisherClock 2 t = f (Real.exp (-2*t)) := by
    rw [hfisher]
    unfold f
    ring
  have hmargin := polynomial_margin hu0 hu
  have hfactor :
      heatRatio 2 t * scale t^2 *
        ((3+1/(2*order 2))*(1-thermalFactor 2 t)-5/2*fisherClock 2 t) ≤
      (3/2)*fisherClock 2 t*(1-thermalFactor 2 t) := by
    rw [heatRatio_two, hscale, hfisher', hthermal]
    norm_num [order]
    convert hmargin using 1 <;> ring
  exact extreme_factor hv ht n hr hfactor

theorem continue_three_eighths {ν : Curve 2} (hv : MomentFlow ν)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 3/8 ≤ scale a)
    (hstart : ScaledD ν a ≤ 3) : ScaledD ν b ≤ 3 := by
  have hd : 2 ≤ (2:ℕ) := le_rfl
  have hcont : ScaledD ν b ≤ (2:ℝ)+1 := by
    apply slice_continue hv ha hab
    · norm_num at hstart ⊢
      exact hstart
    intro x hx n hreg
    have hcap := slice_cost_cap_three_eighths hv (ha.trans_le hx.1)
      (hs.trans (scale_order.mpr hx.1)) n hreg
    nlinarith [hcap]
  norm_num at hcont ⊢
  exact hcont

/-- Continuation needs a uniform cap only for sufficiently fine Gaussian
regularizations.  This is the interface needed by the chord estimate, whose
Fisher bound naturally carries the factor `regR n ^ 2`. -/
theorem slice_continue_eventually {ν : Curve 2} {a b : ℝ}
    (hv : MomentFlow ν) (ha : 0 < a) (hab : a ≤ b)
    (hi : ScaledD ν a ≤ 3)
    (N : ℕ)
    (hc : ∀ x ∈ Icc a b, ∀ n, N ≤ n →
      Regular (flowLog ν (regR n) (regS n) x) → sliceCost ν n x ≤ 3/2) :
    ScaledD ν b ≤ 3 := by
  by_contra hnot
  have hgap : 0 < ScaledD ν b - 3 := sub_pos.mpr (lt_of_not_ge hnot)
  let ε := (ScaledD ν b - 3)/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let C := 3+ε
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
  have hN : ∀ᶠ n : ℕ in atTop, N ≤ n := eventually_ge_atTop N
  have hterminalEventually : ∀ᶠ n : ℕ in atTop,
      scaledGap C (along (flowCoeff ν (regR n) (regS n))
        (flowLog ν (regR n) (regS n))) b ≤ 0 := by
    filter_upwards [hstartEventually, hN] with n hn hnN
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
    have hvalue : (2:ℝ)+1 < sliceValue ν n x := by
      have hprod : C < (Real.exp (2*x)-1)*along M U x := by
        have hgap' : 0 < (Real.exp (2*x)-1)*along M U x-C := by
          by_contra hnot'
          have hle : (Real.exp (2*x)-1)*along M U x-C ≤ 0 := le_of_not_gt hnot'
          exact (not_lt_of_ge
            (mul_nonpos_of_nonneg_of_nonpos hscale.le hle)) (by simpa [scaledGap] using hpos)
        linarith
      dsimp [sliceValue, M, U]
      dsimp [C] at hprod
      linarith
    have hsquare : 1/(2:ℝ) ≤ (sliceValue ν n x-2)^2/2 := by
      have hsq : 1 ≤ (sliceValue ν n x-2)^2 := by
        nlinarith [sq_nonneg (sliceValue ν n x-2-1)]
      exact (div_le_div_of_nonneg_right hsq (by norm_num))
    have hcost := hc x hx n hnN hreg
    unfold sliceCost sliceValue at hcost hsquare hvalue
    dsimp [M, U] at hcost hsquare hvalue ⊢
    linarith
  have hlim := le_of_tendsto (scaled_limit hv (ha.trans_le hab) C) hterminalEventually
  have hbound : ScaledD ν b ≤ C := by
    apply le_of_not_gt
    intro hgt
    exact (not_lt_of_ge hlim) (mul_pos (scale_range (ha.trans_le hab)).1 (sub_pos.mpr hgt))
  dsimp [C, ε] at hbound
  linarith

/-- Replacing the universal clock Fisher cap by an externally supplied
uniform directional Fisher cap.  This is the algebraic bridge from chord
testing to the slice cost. -/
theorem chord_slice_cost_bound {ν : Curve 2} {t : ℝ} (hv : MomentFlow ν)
    (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    {J : ℝ} (hJ : ∀ i, info (flowLog ν (regR n) (regS n) t) i ≤ J) :
    sliceCost ν n t ≤ heatRatio 2 t * scale t^2 *
      ((3+1/(2*order 2))*J-5/2) := by
  let T := sourceTemperature ν n
  let I := fun i => info (flowLog ν (regR n) (regS n) t) i
  let K := heatRatio 2 t * scale t^2
  have hd : 2 ≤ 2 := le_rfl
  have hq : 0 < order 2 := order_pos hd
  have hK : 0 ≤ K := by
    unfold K
    exact mul_nonneg (heatRatio_pos hd t).le (sq_nonneg (scale t))
  obtain ⟨hT,htr,hi,_⟩ := physical_signed_source hd hv ht.le n hr
  have hR0 : 0 ≤ thermalFactor 2 t := (thermalFactor_pos 2 t).le
  have hR1 : thermalFactor 2 t < 1 := thermal_strict hd ht
  have hl := cold_trace hd hT htr hR0 hR1 (by simpa [T,I] using hi)
  have hc (i : Fin 2) : K*I i ≤ K*J :=
    mul_le_mul_of_nonneg_left (hJ i) hK
  have hcost := cold_cost hd hT htr hl hK hc
  apply le_of_mul_le_mul_left _ hq
  calc
    order 2 * sliceCost ν n t ≤
        ∑ i, (3*sourceTemperature ν n i-5/2)*
          (K*info (flowLog ν (regR n) (regS n) t) i) := by
            simpa [loadAxis, K, heatRatio] using (signed_load hv ht n hr)
    _ ≤ (3*(2:ℝ)-5/2)*(K*J)-(5/2)*K*order 2 := by
          simpa [T,I,K,heatRatio] using hcost
    _ = order 2 * (K*((3+1/(2*order 2))*J-5/2)) := by
          unfold order
          field_simp
          ring

private theorem chord_info_uniform {μ : Measure (Space 2)}
    (hs : Standard μ) {t : ℝ} (ht : 0 < t) (i : Fin 2) :
    chordInfo μ 0 2 t i ≤
      (PlaneAxis.s t+PlaneAxis.M t)/((PlaneAxis.s t-PlaneAxis.B t)*
        (PlaneAxis.s t+PlaneAxis.B t)) := by
  have hdiff : 0 ≤ diffusivity μ i := hs.diffusivity_nonneg le_rfl i
  have hM : 0 ≤ PlaneAxis.M t := by
    rw [← PlaneAxis.angular_two]
    unfold Chord.angularWidth
    have hdamp : Chord.damp 2 = 6 := by norm_num [Chord.damp, order]
    have hrate : relaxationRate 2 = 8 := by norm_num [relaxationRate, order]
    rw [hdamp]
    unfold thermalFactor
    rw [hrate]
    change 0 ≤ order 2 * (Real.exp (-6*t) - Real.exp (-8*t))
    have hstep : -8*t ≤ -6*t := by nlinarith
    exact mul_nonneg (by norm_num [order])
      (sub_nonneg.mpr (Real.exp_le_exp.mpr hstep))
  obtain ⟨h0,h2⟩ := PlaneAxis.bands_two t
  have hwidth : PlaneAxis.s t-PlaneAxis.M t ≤ Chord.meanWidth μ t i := by
    rw [Chord.meanWidth, PlaneAxis.angular_two]
    unfold Chord.offset
    have hpos : 0 ≤ PlaneAxis.M t := hM
    have hprod : 0 ≤ PlaneAxis.M t * diffusivity μ i := mul_nonneg hpos hdiff
    unfold PlaneAxis.s PlaneAxis.u scale
    nlinarith
  have hden : 0 < (PlaneAxis.s t-PlaneAxis.B t)*
      (PlaneAxis.s t+PlaneAxis.B t) := by
    have hleft : 0 < PlaneAxis.s t-PlaneAxis.B t := by
      rw [← h0]
      exact bandClock_pos_of_pos (by omega) (by norm_num) (by norm_num) ht
    have hB : 0 ≤ PlaneAxis.B t := by
      unfold PlaneAxis.B PlaneAxis.u PlaneAxis.R
      apply div_nonneg _ (by norm_num)
      apply sub_nonneg.mpr
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hright : 0 < PlaneAxis.s t+PlaneAxis.B t := by
      have hs' : 0 < PlaneAxis.s t := by
        simpa [PlaneAxis.s, PlaneAxis.u, scale] using (scale_range ht).1
      linarith
    exact mul_pos hleft hright
  rw [chordInfo,h0,h2]
  apply div_le_div_of_nonneg_right _ hden.le
  nlinarith [hwidth]

theorem chord_regular_info_bound {ν : Curve 2} (hv : MomentFlow ν)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (i : Fin 2) :
    (regR n)^2 * info (flowLog ν (regR n) (regS n) t) i ≤
      chordInfo (ν 0) 0 2 t i := by
  let μ := ν 0
  have hs : Standard μ := by simpa [μ] using hv.normal 0 le_rfl
  have hδ : MinDiffusion μ 0 := ⟨le_rfl,by norm_num,hs.diffusivity_nonneg le_rfl⟩
  let _ : NeZero 2 := ⟨by omega⟩
  have hcap := chord_measure_test hv rfl hδ (by norm_num) le_rfl
    (fun j => (chord_top (by omega : 2 ≤ 2) hs hδ).2.2 j |>.trans
      (chord_top (by omega : 2 ≤ 2) hs hδ).2.1) ht i
  have hprob : IsProbabilityMeasure (ν t) := (hv.normal t ht.le).prob
  have hm : SecondMoments (ν t) := (hv.normal t ht.le).toSecondMoments
  have h := hcap.mix_info hm (rescaling_reg n).1 (rescaling_reg n).2.1
  simpa [flowLog, μ, order] using h

theorem chord_regular_slice_cost {ν : Curve 2} (hv : MomentFlow ν)
    {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t)) :
    sliceCost ν n t ≤ heatRatio 2 t * scale t^2 *
      ((3+1/(2*order 2)) *
        ((PlaneAxis.s t+PlaneAxis.M t)/((PlaneAxis.s t-PlaneAxis.B t)*
          (PlaneAxis.s t+PlaneAxis.B t)) / (regR n)^2) - 5/2) := by
  have hrs := rescaling_reg n
  have hden : 0 < (regR n)^2 := sq_pos_of_pos hrs.1
  have hJ (i : Fin 2) :
      info (flowLog ν (regR n) (regS n) t) i ≤
        (PlaneAxis.s t+PlaneAxis.M t)/((PlaneAxis.s t-PlaneAxis.B t)*
          (PlaneAxis.s t+PlaneAxis.B t)) / (regR n)^2 := by
    apply (le_div_iff₀ hden).2
    calc
      info (flowLog ν (regR n) (regS n) t) i * (regR n)^2 =
          (regR n)^2 * info (flowLog ν (regR n) (regS n) t) i := by ring
      _ ≤ chordInfo (ν 0) 0 2 t i := chord_regular_info_bound hv ht n i
      _ ≤ _ := chord_info_uniform (hv.normal 0 le_rfl) ht i
  exact chord_slice_cost_bound hv ht n hr hJ

private def chordMarginPoly (u : ℝ) : ℝ :=
  3/2-3*u-17/15*u^2+12/5*u^3+317/45*u^4-167/9*u^5+
    1208/45*u^6-958/45*u^7+457/90*u^8+10/9*u^9-
    5/9*u^10+10/9*u^11-5/9*u^12

private theorem chord_margin_poly_nonneg {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ 16/25) : 0 ≤ chordMarginPoly u := by
  let x := 25*u/16
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by dsimp [x]; nlinarith
  have heq : chordMarginPoly u =
      (3/2)*(1-x)^12 + (67/50)*12*x*(1-x)^11 +
      (725773/618750)*66*x^2*(1-x)^10 +
      (2347873/2343750)*220*x^3*(1-x)^9 +
      (14472231049/17402343750)*495*x^4*(1-x)^8 +
      (1291030633/1933593750)*792*x^5*(1-x)^7 +
      (290108386121/563964843750)*924*x^6*(1-x)^6 +
      (757158459119/2014160156250)*792*x^7*(1-x)^5 +
      (580521188919299/2265930175781250)*495*x^8*(1-x)^4 +
      (39959119330211/251770019531250)*220*x^9*(1-x)^3 +
      (35800437528237/419616699218750)*66*x^10*(1-x)^2 +
      (33572613591783/953674316406250)*12*x^11*(1-x) +
      (118253084434407/23841857910156250)*x^12 := by
    dsimp [chordMarginPoly, x]
    ring
  rw [heq]
  positivity

private theorem chord_margin_scalar {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ 16/25) :
    2*u^2*(1-u)^2 *
      ((56/15)*((1-u+u^3-u^4)/((1-u)^2-((u-u^4)/3)^2))-5/2) ≤ 3/2 := by
  have hu1 : u ≤ 1 := by linarith
  have hB0 : 0 ≤ (u-u^4)/3 := by
    have hfact : u-u^4 = u*(1-u)*(1+u+u^2) := by ring
    rw [hfact]
    positivity
  have hBlt : (u-u^4)/3 < 1-u := by
    have hpow : u^4 ≤ u := by nlinarith [hB0]
    have hpos : 0 < 3-4*u := by nlinarith
    nlinarith [sq_nonneg (u^2)]
  have hden : 0 < (1-u)^2-((u-u^4)/3)^2 := by
    nlinarith [sq_nonneg (1-u-(u-u^4)/3), sq_nonneg (1-u+(u-u^4)/3)]
  have hp := chord_margin_poly_nonneg hu0 hu
  have hpoly : chordMarginPoly u =
      (3/2)*((1-u)^2-((u-u^4)/3)^2) -
        2*u^2*(1-u)^2*((56/15)*(1-u+u^3-u^4)-
          (5/2)*((1-u)^2-((u-u^4)/3)^2)) := by
    dsimp [chordMarginPoly]
    ring
  rw [hpoly] at hp
  let A := 2*u^2*(1-u)^2
  let D := (1-u)^2-((u-u^4)/3)^2
  let N := (56/15)*(1-u+u^3-u^4)-(5/2)*D
  have hraw : A*N ≤ (3/2)*D := by
    dsimp [A,N,D]
    nlinarith [hp]
  have hdenPrime : 9-u*18+u^2*8+u^5*2-u^8 ≠ 0 := by
    have heq : 9-u*18+u^2*8+u^5*2-u^8 =
        9*((1-u)^2-((u-u^4)/3)^2) := by ring
    rw [heq]
    exact mul_ne_zero (by norm_num) (ne_of_gt hden)
  have hform :
      2*u^2*(1-u)^2 *
        ((56/15)*((1-u+u^3-u^4)/((1-u)^2-((u-u^4)/3)^2))-5/2) =
      (A*N)/D := by
    apply (eq_div_iff (ne_of_gt hden)).2
    calc
      (2*u^2*(1-u)^2 *
        ((56/15)*((1-u+u^3-u^4)/((1-u)^2-((u-u^4)/3)^2))-5/2)) *
          ((1-u)^2-((u-u^4)/3)^2) =
        2*u^2*(1-u)^2 *
          ((56/15)*((1-u+u^3-u^4)/((1-u)^2-((u-u^4)/3)^2)*
            ((1-u)^2-((u-u^4)/3)^2))-
            (5/2)*((1-u)^2-((u-u^4)/3)^2)) := by ring
      _ = 2*u^2*(1-u)^2 *
          ((56/15)*(1-u+u^3-u^4)-
            (5/2)*((1-u)^2-((u-u^4)/3)^2)) := by
              rw [div_mul_cancel₀ _ (ne_of_gt hden)]
      _ = A*N := by dsimp [A,N,D]
  rw [hform]
  exact (div_le_iff₀ hden).2 (by simpa [A,N,D] using hraw)


theorem chord_regular_slice_cap {ν : Curve 2} (hv : MomentFlow ν)
    {t : ℝ} (ht : 0 < t) (hs : 9/25 ≤ scale t) (n : ℕ) (hn : 14 ≤ n)
    (hr : Regular (flowLog ν (regR n) (regS n) t)) :
    sliceCost ν n t ≤ 3/2 := by
  let v := Real.exp (-2*t)
  let X := (PlaneAxis.s t+PlaneAxis.M t)/
    ((PlaneAxis.s t-PlaneAxis.B t)*(PlaneAxis.s t+PlaneAxis.B t))
  have hscale : scale t = 1-v := by simp [scale,v]
  have hv0 : 0 ≤ v := (Real.exp_pos _).le
  have hvle : v ≤ 16/25 := by
    rw [hscale] at hs
    dsimp [v]
    linarith
  have hvlt : v < 1 := by linarith
  have hnum : 0 ≤ 1-v+v^3-v^4 := by
    have hfac : 1-v+v^3-v^4=(1-v)*(1+v^3) := by ring
    rw [hfac]
    positivity
  have hB0 : 0 ≤ (v-v^4)/3 := by
    have hfac : v-v^4=v*(1-v)*(1+v+v^2) := by ring
    rw [hfac]
    positivity
  have hBlt : (v-v^4)/3 < 1-v := by
    have hpos : 0 < 3-4*v := by nlinarith
    nlinarith [sq_nonneg (v^2)]
  have hden : 0 < (1-v)^2-((v-v^4)/3)^2 := by
    nlinarith [sq_nonneg (1-v-(v-v^4)/3),sq_nonneg (1-v+(v-v^4)/3)]
  have hR : PlaneAxis.R t = v^4 := by
    dsimp [PlaneAxis.R,v]
    calc
      Real.exp (-8*t) =
          Real.exp (((-2*t)+(-2*t))+((-2*t)+(-2*t))) := by congr 1; ring
      _ = Real.exp (-2*t)^4 := (exp_pow_four (-2*t)).symm
  have hX : X =
      (1-v+v^3-v^4)/((1-v)^2-((v-v^4)/3)^2) := by
    dsimp [X]
    rw [PlaneAxis.s,PlaneAxis.M,PlaneAxis.B,PlaneAxis.u,hR]
    congr 1 <;> ring
  have hX_nonneg : 0 ≤ X := by
    rw [hX]
    exact div_nonneg hnum hden.le
  have hrescale := rescaling_reg n
  have hnat : 16 ≤ n+2 := by omega
  have hnreal : (16:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hnat
  have hregS : regS n ≤ 1/16 := by
    unfold regS
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+2)).2
    nlinarith [hnreal]
  have hreg : 15/16 ≤ (regR n)^2 := by
    linarith [hrescale.2.2,hregS]
  have hregpos : 0 < (regR n)^2 := sq_pos_of_pos hrescale.1
  have hcoef : (7/2)/(regR n)^2 ≤ 56/15 := by
    apply (div_le_iff₀ hregpos).2
    nlinarith [hreg]
  have hbracket :
      (7/2)*(X/(regR n)^2)-5/2 ≤ (56/15)*X-5/2 := by
    have heq : (7/2)*(X/(regR n)^2)=((7/2)/(regR n)^2)*X := by
      field_simp [ne_of_gt hregpos]
    rw [heq]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right hcoef hX_nonneg) _
  have hcost := chord_regular_slice_cost hv ht n hr
  have hcost' : sliceCost ν n t ≤ heatRatio 2 t*scale t^2*
      ((7/2)*(X/(regR n)^2)-5/2) := by
    have ho : order 2 = 1 := by norm_num [order]
    have hcoef' : 3+1/(2*order 2)=7/2 := by rw [ho]; norm_num
    have hcost'' := hcost
    rw [hcoef'] at hcost''
    simpa only [X] using hcost''
  have hK : heatRatio 2 t*scale t^2=2*v^2*(1-v)^2 := by
    rw [heatRatio_two,hscale]
  have hscalar := chord_margin_scalar hv0 hvle
  have hscalar' : 2*v^2*(1-v)^2*((56/15)*X-5/2) ≤ 3/2 := by
    rw [hX]
    exact hscalar
  rw [hK] at hcost'
  exact hcost'.trans
    ((mul_le_mul_of_nonneg_left hbracket (by positivity)).trans hscalar')

#print axioms chord_regular_slice_cap


/-- Uniform directional Fisher control gives continuation for every later
time once the initial point lies in the explicit 9/25 scale regime. -/
theorem continue_from {ν : Curve 2} (hv : MomentFlow ν)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 9/25 ≤ scale a)
    (hstart : ScaledD ν a ≤ 3) : ScaledD ν b ≤ 3 := by
  apply slice_continue_eventually hv ha hab hstart 14
  intro x hx n hn hreg
  exact chord_regular_slice_cap hv (ha.trans_le hx.1)
    (hs.trans (scale_order.mpr hx.1)) n hn hreg

#print axioms continue_from
end PlaneLate

end
end Landau.Sharp
