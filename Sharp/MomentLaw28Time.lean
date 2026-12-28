module
public import Sharp.MomentLaw28Estimate
public import Sharp.Poly28Law
@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open Landau.Velocity.Atom
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.style.haveILetI false

namespace MomentLaw28

variable {d : ℕ} [NeZero d] {μ : Measure (Space d)} {z : Space d}

def capMoment (η R t : ℝ) : ℝ :=
  pairing (tagLaw μ z 1 t) (capTest (d := d) η R) + cappedExp η R (2*R)

theorem capMoment_eq_integral {η R t : ℝ} (hd : 2 ≤ d) (hR : 0 < R) (hη : 0 ≤ η)
    (hμ : Standard μ) (ht : 0 ≤ t) :
    capMoment (μ := μ) (z := z) η R t =
      ∫ x, cappedExp η R (r2 x) ∂tagLaw μ z 1 t := by
  let ν := tagLaw μ z 1 t
  have hp : IsProbabilityMeasure ν := HighLaw28.tagLaw_linear hd μ z hμ |>.prob t ht
  letI : IsProbabilityMeasure ν := hp
  have hcap : Integrable (fun x => cappedExp η R (r2 x)) ν :=
    cappedExp_integrable hR hη ν
  have htest : Integrable (capTest (d := d) η R) ν :=
    (capTest_smooth η R).continuous.integrable_of_hasCompactSupport (capTest_compact η R hR)
  have hpoint (x : Space d) :
      capTest (d := d) η R x + cappedExp η R (2*R) = cappedExp η R (r2 x) := by
    simp [capTest,radialLift,capRemainder]
  unfold capMoment pairing
  calc
    (∫ x, capTest (d := d) η R x ∂ν) + cappedExp η R (2*R) =
        (∫ x, capTest (d := d) η R x ∂ν) + ∫ _x, cappedExp η R (2*R) ∂ν := by
          simp [Measure.real_def]
    _ = ∫ x, capTest (d := d) η R x + cappedExp η R (2*R) ∂ν := by
          rw [integral_add htest (integrable_const _)]
    _ = ∫ x, cappedExp η R (r2 x) ∂ν := by
          apply integral_congr_ae
          exact ae_of_all _ hpoint

theorem capMoment_continuous (η R : ℝ) (hd : 2 ≤ d) (hR : 0 < R)
    (hμ : Standard μ) :
    ContinuousOn (capMoment (μ := μ) (z := z) η R) (Ici (0:ℝ)) := by
  have hlin := HighLaw28.tagLaw_linear hd μ z hμ
  have hF : ContinuousOn
      (fun t => pairing (tagLaw μ z 1 t) (capTest (d := d) η R)) (Ici (0:ℝ)) :=
    hlin.cont _ (capTest_smooth η R).continuous (capTest_compact η R hR)
  exact hF.add continuousOn_const

theorem capMoment_hasDerivAt {η R t : ℝ} (hd : 2 ≤ d) (hR : 0 < R)
    (hμ : Standard μ) (ht : 0 < t) :
    HasDerivAt (capMoment (μ := μ) (z := z) η R)
      (∫ x, Landau.Velocity.backward (prescribed μ t)
        (capTest (d := d) η R) x ∂tagLaw μ z 1 t) t := by
  have hlin := HighLaw28.tagLaw_linear hd μ z hμ
  have htestC : ContDiff ℝ ∞ (capTest (d := d) η R) := capTest_smooth η R
  have htestK : HasCompactSupport (capTest (d := d) η R) := capTest_compact η R hR
  have hF : ContinuousOn
      (fun s => pairing (tagLaw μ z 1 s) (capTest (d := d) η R)) (Ici (0:ℝ)) :=
    hlin.cont _ htestC.continuous htestK
  have hG : ContinuousOn
      (fun s => pairing (tagLaw μ z 1 s)
        (Landau.Velocity.backward (prescribed μ s) (capTest (d := d) η R))) (Ioi 0) := by
    exact (tag_rhs_cont htestC htestK (fun i => prescribed_cont μ i)
      (fun s hs => hlin.prob s hs)
      (fun f hf hk => hlin.cont f hf hk)).mono Ioi_subset_Ici_self
  have hEq := hlin.equation (capTest (d := d) η R) htestC htestK
  have hd := hEq.classical hF hG ht
  change HasDerivAt
    (fun s => pairing (tagLaw μ z 1 s) (capTest (d := d) η R) +
      cappedExp η R (2*R))
    (∫ x, Landau.Velocity.backward (prescribed μ t)
      (capTest (d := d) η R) x ∂tagLaw μ z 1 t) t
  simpa [pairing] using hd.add_const (cappedExp η R (2*R))

theorem capMoment_differential_le {η R t : ℝ} (hd : 2 ≤ d) (hR : 0 < R)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hμ : Standard μ) (ht : 0 < t) :
    (∫ x, Landau.Velocity.backward (prescribed μ t)
      (capTest (d := d) η R) x ∂tagLaw μ z 1 t) ≤
        4*(d:ℝ)*η*capMoment (μ := μ) (z := z) η R t := by
  have hlin := HighLaw28.tagLaw_linear hd μ z hμ
  have hp : IsProbabilityMeasure (tagLaw μ z 1 t) := hlin.prob t ht.le
  letI : IsProbabilityMeasure (tagLaw μ z 1 t) := hp
  have hcap : Integrable (fun x => cappedExp η R (r2 x)) (tagLaw μ z 1 t) :=
    cappedExp_integrable hR hη _
  have hback : Integrable
      (fun x => Landau.Velocity.backward (prescribed μ t)
        (capTest (d := d) η R) x) (tagLaw μ z 1 t) :=
    (smooth_backward (prescribed μ t) (capTest_smooth η R)).continuous.integrable_of_hasCompactSupport
      (compact_backward (prescribed μ t) (capTest_compact η R hR))
  have hM (i : Fin d) : 0 ≤ prescribed μ t i ∧ prescribed μ t i ≤ 2 := by
    have ha := LinearMoments.prescribed_abs_le_two
      (ν := fun _ : ℝ => μ) hμ hd i ht.le
    exact ⟨(hμ.prescribed_allowed hd ht.le).nonneg i,(abs_le.mp ha).2⟩
  have hpoint (x : Space d) :
      Landau.Velocity.backward (prescribed μ t) (capTest (d := d) η R) x ≤
        4*(d:ℝ)*η*cappedExp η R (r2 x) :=
    capTest_backward_le hR hη hη' (prescribed μ t) hM x
  have hineq : (∫ x, Landau.Velocity.backward (prescribed μ t)
      (capTest (d := d) η R) x ∂tagLaw μ z 1 t) ≤
        4*(d:ℝ)*η * ∫ x, cappedExp η R (r2 x) ∂tagLaw μ z 1 t := by
    calc
      _ ≤ ∫ x, (4*(d:ℝ)*η)*cappedExp η R (r2 x) ∂tagLaw μ z 1 t :=
        integral_mono hback (hcap.const_mul (4*(d:ℝ)*η)) hpoint
      _ = 4*(d:ℝ)*η * ∫ x, cappedExp η R (r2 x) ∂tagLaw μ z 1 t := by
        rw [integral_const_mul]
  calc
    _ ≤ 4*(d:ℝ)*η * ∫ x, cappedExp η R (r2 x) ∂tagLaw μ z 1 t := hineq
    _ = 4*(d:ℝ)*η*capMoment (μ := μ) (z := z) η R t := by
      rw [← capMoment_eq_integral hd hR hη hμ ht.le]

theorem capMoment_zero {η R : ℝ} (hR : 0 < R) (hRz : r2 z ≤ R) :
    capMoment (μ := μ) (z := z) η R 0 = Real.exp (η*r2 z) := by
  have hstart : tagLaw μ z 1 0 = Measure.dirac z := by
    change (Landau.Velocity.Walk.physical μ).curve (Measure.dirac z) 1 0 = _
    exact System.curve_zero _ _
  unfold capMoment
  rw [hstart]
  have hinner := cappedExp_eq_exp_on_inner (η := η) (R := R)
    hR (r2_nonneg z) hRz
  simp [pairing,capTest,radialLift,capRemainder,hinner]

theorem capMoment_bound {η R t : ℝ} (hd : 2 ≤ d) (hR : 0 < R)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hRz : r2 z ≤ R)
    (hμ : Standard μ) (ht : 0 ≤ t) :
    capMoment (μ := μ) (z := z) η R t ≤
      Real.exp (4*(d:ℝ)*η*t) * Real.exp (η*r2 z) := by
  rcases ht.eq_or_lt with ht0|htpos
  · subst t
    rw [capMoment_zero hR hRz]
    simp
  · let C : ℝ := 4*(d:ℝ)*η
    let Ψ : ℝ → ℝ := fun s => Real.exp (-C*s)*capMoment (μ := μ) (z := z) η R s
    let G : ℝ → ℝ := fun s =>
      ∫ x, Landau.Velocity.backward (prescribed μ s) (capTest (d := d) η R) x
        ∂tagLaw μ z 1 s
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hContH : ContinuousOn (capMoment (μ := μ) (z := z) η R) (Icc 0 t) :=
      (capMoment_continuous η R hd hR hμ).mono fun _ hs => hs.1
    have hContΨ : ContinuousOn Ψ (Icc 0 t) := by
      have he : ContinuousOn (fun s : ℝ => Real.exp (-C*s)) (Icc 0 t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      exact he.mul hContH
    have hderiv (s : ℝ) (hs : 0 < s) : HasDerivAt Ψ
        (Real.exp (-C*s)*(G s-C*capMoment (μ := μ) (z := z) η R s)) s := by
      have harg : HasDerivAt (fun u : ℝ => -C*u) (-C) s := by
        simpa [mul_comm] using (hasDerivAt_id s).const_mul (-C)
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (-C*u))
          (Real.exp (-C*s)*(-C)) s := by
        have h := (Real.hasDerivAt_exp (-C*s)).comp s harg
        simpa [Function.comp_def,mul_comm] using h
      have hH := capMoment_hasDerivAt (μ := μ) (z := z) (η := η) (R := R)
        (t := s) hd hR hμ hs
      dsimp [Ψ,G]
      convert hexp.mul hH using 1
      ring
    have hnonpos (s : ℝ) (hs : s ∈ interior (Icc (0:ℝ) t)) : deriv Ψ s ≤ 0 := by
      have hs' : s ∈ Ioo (0:ℝ) t := by simpa [interior_Icc] using hs
      have hd' := (hderiv s hs'.1).deriv
      rw [hd']
      have hgen := capMoment_differential_le (μ := μ) (z := z) (η := η)
        (R := R) (t := s) hd hR hη hη' hμ hs'.1
      have hinner : G s-C*capMoment (μ := μ) (z := z) η R s ≤ 0 := by
        dsimp [C,G]
        linarith [hgen]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinner
    have hanti : AntitoneOn Ψ (Icc (0:ℝ) t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hContΨ
        (fun s hs => by
          have hsi : s ∈ Ioo (0:ℝ) t := by simpa [interior_Icc] using hs
          exact (hderiv s hsi.1).differentiableAt.differentiableWithinAt)
        hnonpos
    have h0mem : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,htpos.le⟩
    have htmem : t ∈ Icc 0 t := ⟨htpos.le,le_rfl⟩
    have hdecay : Ψ t ≤ Ψ 0 := hanti h0mem htmem htpos.le
    have hscale := mul_le_mul_of_nonneg_left hdecay (Real.exp_pos (C*t)).le
    have hid : Real.exp (C*t)*(Real.exp (-C*t)*capMoment (μ := μ) (z := z) η R t) =
        capMoment (μ := μ) (z := z) η R t := by
      rw [← mul_assoc,← Real.exp_add]
      simp
    have h0 := capMoment_zero (μ := μ) (z := z) (η := η) (R := R) hR hRz
    calc
      capMoment (μ := μ) (z := z) η R t =
          Real.exp (C*t)*(Real.exp (-C*t)*capMoment (μ := μ) (z := z) η R t) := hid.symm
      _ ≤ Real.exp (C*t)*capMoment (μ := μ) (z := z) η R 0 := by
        simpa [Ψ] using hscale
      _ = Real.exp (4*(d:ℝ)*η*t)*Real.exp (η*r2 z) := by
        rw [h0]

end MomentLaw28
end
end Landau.Sharp
