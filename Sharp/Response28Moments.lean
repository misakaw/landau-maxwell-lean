module
public import Sharp.Ray28Path
public import Sharp.Weight28Ready
public import Sharp.HighLaw28UI
public import Sharp.ShiftPolar28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Dual
namespace Ray

variable {d : ℕ} [NeZero d] {μ : Measure (Space d)}

def J (z v : Space d) (t : ℝ) : Space d := fun i =>
  avg (fun j => z j * v j) * Real.exp (-2*t) +
    (z i * v i - avg (fun j => z j * v j)) * Real.exp (-(fast d)*t)

def Jpool (μ : Measure (Space d)) (k : Fin d) (t : ℝ) : Space d := fun i =>
  avg (fun j => if j = k then 0 else diagonal μ j) * Real.exp (-2*t) +
    ((if i = k then 0 else diagonal μ i) -
      avg (fun j => if j = k then 0 else diagonal μ j)) * Real.exp (-(fast d)*t)

private theorem ray_diag_response (hd : 2 ≤ d) (hs : Standard μ) (_hr : Rich μ)
    (z v : Space d) (t : ℝ) (ht : 0 ≤ t) (i : Fin d) :
    diagonal (tagLaw μ (z+v) 1 t) i - diagonal (tagLaw μ (z-v) 1 t) i =
      4 * J z v t i := by
  let νp : Curve d := tagLaw μ (z+v) 1
  let νm : Curve d := tagLaw μ (z-v) 1
  let M : ℝ → Fin d → ℝ := prescribed μ
  have hpLaw : LinearLaw M νp := by
    simpa only [νp, M] using HighLaw28.tagLaw_linear hd μ (z+v) hs
  have hmLaw : LinearLaw M νm := by
    simpa only [νm, M] using HighLaw28.tagLaw_linear hd μ (z-v) hs
  have hM : ∀ j s, 0 ≤ s → |M s j| ≤ 2 := by
    intro j s hs0
    simpa only [M] using LinearMoments.prescribed_abs_le_two
      (ν := fun _ : ℝ => μ) hs hd j hs0
  let S : ℝ → ℝ := fun s =>
    (∫ x, r2 x ∂νp s) - (∫ x, r2 x ∂νm s)
  have hScont : ContinuousOn S (Ici (0:ℝ)) := by
    have hc_p := LinearMoments.moment_continuous
      HighMoments.r2_polynomialMoment hpLaw hpLaw.dim hM
    have hc_m := LinearMoments.moment_continuous
      HighMoments.r2_polynomialMoment hmLaw hmLaw.dim hM
    exact hc_p.sub hc_m
  have hSderiv : ∀ s, 0 < s → HasDerivAt S (-2*S s) s := by
    intro s hs0
    have hR_p := LinearMoments.rhs_r2 hpLaw hpLaw.dim hs0.le
    have hR_m := LinearMoments.rhs_r2 hmLaw hmLaw.dim hs0.le
    have hD_p := LinearMoments.moment_deriv HighMoments.r2_polynomialMoment
      hpLaw hpLaw.dim hM (LinearMoments.rhs_r2_continuous hpLaw hpLaw.dim hM
        (fun j => prescribed_cont μ j)) hs0
    have hD_m := LinearMoments.moment_deriv HighMoments.r2_polynomialMoment
      hmLaw hmLaw.dim hM (LinearMoments.rhs_r2_continuous hmLaw hmLaw.dim hM
        (fun j => prescribed_cont μ j)) hs0
    rw [hR_p] at hD_p
    rw [hR_m] at hD_m
    have hT_p : (∑ j, diagonal (νp s) j) = ∫ x, r2 x ∂νp s :=
      (hpLaw.second s hs0.le).total.value.symm
    have hT_m : (∑ j, diagonal (νm s) j) = ∫ x, r2 x ∂νm s :=
      (hmLaw.second s hs0.le).total.value.symm
    have hsum := hD_p.sub hD_m
    apply HasDerivAt.congr_deriv hsum
    dsimp [S]
    rw [hT_p, hT_m]
    ring
  have hS0 : S 0 = 4 * (∑ j, z j * v j) := by
    have hzp : νp 0 = Measure.dirac (z+v) := by
      change (Landau.Velocity.Walk.physical μ).curve (Measure.dirac (z+v)) 1 0 = _
      exact System.curve_zero _ _
    have hzm : νm 0 = Measure.dirac (z-v) := by
      change (Landau.Velocity.Walk.physical μ).curve (Measure.dirac (z-v)) 1 0 = _
      exact System.curve_zero _ _
    dsimp [S]
    rw [hzp, hzm]
    simp only [integral_dirac, r2]
    calc
      (∑ j, (z+v) j ^ 2) - (∑ j, (z-v) j ^ 2) =
          ∑ j, ((z+v) j ^ 2 - (z-v) j ^ 2) := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ j, 4*z j*v j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Pi.add_apply, Pi.sub_apply]
        ring_nf
      _ = ∑ j, 4*(z j*v j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 4 * (∑ j, z j*v j) := by rw [Finset.mul_sum]
  have hSode : ∀ s, 0 < s → HasDerivAt S (2*(0-S s)) s := by
    intro s hs0
    convert hSderiv s hs0 using 1
    ring
  have hSsol := HighMoments.scalar_linear_ode_solution
    (A := 0) (rate := 2) hScont hSode ht
  have hSval : S t = 4 * (∑ j, z j * v j) * Real.exp (-2*t) := by
    rw [hSsol, hS0]
    ring
  let D : ℝ → ℝ := fun s => diagonal (νp s) i - diagonal (νm s) i
  have hDcont : ContinuousOn D (Ici (0:ℝ)) := by
    have hc_p := LinearMoments.moment_continuous
      (Conservation.pairMoment_spec i i) hpLaw hpLaw.dim hM
    have hc_m := LinearMoments.moment_continuous
      (Conservation.pairMoment_spec i i) hmLaw hmLaw.dim hM
    have hc_p' : ContinuousOn (fun s => rawMoment (νp s) i i) (Ici (0:ℝ)) := by
      simpa only [rawMoment, pairing, Conservation.pairMoment] using hc_p
    have hc_m' : ContinuousOn (fun s => rawMoment (νm s) i i) (Ici (0:ℝ)) := by
      simpa only [rawMoment, pairing, Conservation.pairMoment] using hc_m
    change ContinuousOn ((fun s => rawMoment (νp s) i i) -
      (fun s => rawMoment (νm s) i i)) (Ici (0:ℝ))
    exact hc_p'.sub hc_m'
  have hDderiv : ∀ s, 0 < s →
      HasDerivAt D ((2/order d)*S s - fast d*D s) s := by
    intro s hs0
    have hR_p := LinearMoments.rhs_pairMoment hpLaw hpLaw.dim hs0.le i i
    have hR_m := LinearMoments.rhs_pairMoment hmLaw hmLaw.dim hs0.le i i
    have hMc : ∀ j, Continuous (fun s => M s j) := fun j => by
      simpa only [M] using prescribed_cont μ j
    have hC_p := LinearMoments.rhs_pairMoment_continuous hpLaw hpLaw.dim hM hMc i i
    have hC_m := LinearMoments.rhs_pairMoment_continuous hmLaw hmLaw.dim hM hMc i i
    have hP_p := LinearMoments.moment_deriv (Conservation.pairMoment_spec i i)
      hpLaw hpLaw.dim hM hC_p hs0
    have hP_m := LinearMoments.moment_deriv (Conservation.pairMoment_spec i i)
      hmLaw hmLaw.dim hM hC_m hs0
    rw [hR_p] at hP_p
    rw [hR_m] at hP_m
    have hTr_p : (∑ j, diagonal (νp s) j) = ∫ x, r2 x ∂νp s :=
      (hpLaw.second s hs0.le).total.value.symm
    have hTr_m : (∑ j, diagonal (νm s) j) = ∫ x, r2 x ∂νm s :=
      (hmLaw.second s hs0.le).total.value.symm
    have hsum := hP_p.sub hP_m
    apply HasDerivAt.congr_deriv hsum
    dsimp [D, S]
    rw [hTr_p, hTr_m]
    simp [Landau.Velocity.diagonal]
    unfold fast
    field_simp [(order_pos hd).ne']
    ring
  have hD0 : D 0 = 4*z i*v i := by
    have hzp : νp 0 = Measure.dirac (z+v) := by
      change (Landau.Velocity.Walk.physical μ).curve (Measure.dirac (z+v)) 1 0 = _
      exact System.curve_zero _ _
    have hzm : νm 0 = Measure.dirac (z-v) := by
      change (Landau.Velocity.Walk.physical μ).curve (Measure.dirac (z-v)) 1 0 = _
      exact System.curve_zero _ _
    dsimp [D]
    rw [hzp, hzm]
    simp [Landau.Velocity.diagonal, rawMoment]
    ring
  let G : ℝ → ℝ := fun s => D s - S s/(d:ℝ)
  have hGcont : ContinuousOn G (Ici (0:ℝ)) := hDcont.sub (hScont.div_const _)
  have hGderiv : ∀ s, 0 < s → HasDerivAt G (-fast d*G s) s := by
    intro s hs0
    have hdS := hSderiv s hs0
    have hdD := hDderiv s hs0
    apply HasDerivAt.congr_deriv (hdD.sub (hdS.div_const (d:ℝ)))
    dsimp [G]
    have hdpos : (d:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    have hq : order d ≠ 0 := (order_pos hd).ne'
    have hdD : (d:ℝ) = order d + 1 := by unfold order; ring
    have hq1 : order d + 1 ≠ 0 := by rw [← hdD]; exact hdpos
    have hcoef : (2/order d) + 2/(d:ℝ) = fast d/(d:ℝ) := by
      rw [hdD]
      unfold fast
      field_simp [hq, hq1]
      ring
    linear_combination (S s) * hcoef
  have hG0 : G 0 = 4*(z i*v i - avg (fun j => z j*v j)) := by
    dsimp [G]
    rw [hD0, hS0, avg]
    have hdpos : (d:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    field_simp [hdpos]
  have hGsol := HighMoments.scalar_linear_ode_solution
    (A := 0) (rate := fast d) hGcont (by
      intro s hs0
      have hh := hGderiv s hs0
      convert hh using 1
      ring) ht
  have hGval : G t = 4*(z i*v i - avg (fun j => z j*v j)) *
      Real.exp (-(fast d)*t) := by
    rw [hGsol, hG0]
    ring
  have hDval : D t = 4*J z v t i := by
    have hEq : D t = G t + S t/(d:ℝ) := by dsimp [G]; ring
    rw [hEq, hGval, hSval]
    dsimp [J]
    unfold avg
    have hdpos : (d:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    field_simp [hdpos]
    ring
  simpa [D, νp, νm] using hDval

omit [NeZero d] in
private theorem linear_quad_integral {M : ℝ → Fin d → ℝ} {ν : Curve d}
    (h : LinearLaw M ν) (q : Space d) (t : ℝ) (ht : 0 ≤ t) :
    pairing (ν t) (quad q) = ∑ i, (q i/2) * diagonal (ν t) i := by
  have hsum : Mean (ν t) (∑ i, (q i/2) * diagonal (ν t) i)
      (fun x => ∑ i, (q i/2) * (x i)^2) := by
    apply Mean.univ
    intro i
    exact ((h.second t ht).mean_second i).scale (q i/2)
  have hquad := hsum.congr (fun x => rfl)
  exact hquad.value

omit [NeZero d] in
private theorem avg_weighted {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (r : ι → Space d) :
    ∑ a, w a * avg (r a) = avg (fun i => ∑ a, w a * r a i) := by
  have hsum : ∑ a, w a * (∑ i, r a i) = ∑ i, ∑ a, w a * r a i := by
    calc
      ∑ a, w a * (∑ i, r a i) = ∑ a, ∑ i, w a * r a i := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
      _ = ∑ i, ∑ a, w a * r a i := Finset.sum_comm
  unfold avg
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, hsum, Finset.sum_div]

omit [NeZero d] in
private theorem weighted_J {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (r : ι → Space d) (t : ℝ) (i : Fin d) :
    ∑ a, w a * J (r a) (fun _ => 1) t i =
      J (fun j => ∑ a, w a * r a j) (fun _ => 1) t i := by
  have havg := avg_weighted w r
  have hdiff : ∑ a, w a * (r a i-avg (r a)) =
      (∑ a, w a*r a i) - ∑ a, w a*avg (r a) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
  unfold J
  simp only [mul_one]
  calc
    ∑ a, w a * (avg (r a) * Real.exp (-2*t) +
        (r a i - avg (r a)) * Real.exp (-(fast d)*t)) =
      (∑ a, w a * avg (r a)) * Real.exp (-2*t) +
        (∑ a, w a * (r a i-avg (r a))) * Real.exp (-(fast d)*t) := by
          calc
            _ = ∑ a, ((w a*avg (r a))*Real.exp (-2*t) +
                (w a*(r a i-avg (r a)))*Real.exp (-(fast d)*t)) := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  ring
            _ = (∑ a, w a*avg (r a))*Real.exp (-2*t) +
                (∑ a, w a*(r a i-avg (r a)))*Real.exp (-(fast d)*t) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ = avg (fun j => ∑ a, w a * r a j) * Real.exp (-2*t) +
        ((∑ a, w a * r a i) - avg (fun j => ∑ a, w a * r a j)) *
          Real.exp (-(fast d)*t) := by rw [havg, hdiff, havg]

theorem change_quad_eq_J (hd : 2 ≤ d) (hs : Standard μ) (hr : Rich μ)
    (z v q : Space d) (t : ℝ) (ht : 0 ≤ t) :
    change μ z v t (quad q) 1 = ∑ i, q i * J z v t i := by
  let νp : Curve d := tagLaw μ (z+v) 1
  let νm : Curve d := tagLaw μ (z-v) 1
  let M : ℝ → Fin d → ℝ := prescribed μ
  have hpLaw : LinearLaw M νp := by
    simpa only [νp, M] using HighLaw28.tagLaw_linear hd μ (z+v) hs
  have hmLaw : LinearLaw M νm := by
    simpa only [νm, M] using HighLaw28.tagLaw_linear hd μ (z-v) hs
  have hp := linear_quad_integral hpLaw q t ht
  have hm := linear_quad_integral hmLaw q t ht
  have hresp (i : Fin d) := ray_diag_response hd hs hr z v t ht i
  have hchange : change μ z v t (quad q) 1 =
      (pairing (νp t) (quad q) - pairing (νm t) (quad q))/2 := by
    simp [change, expect, pairing, νp, νm, Landau.Velocity.Atom.tagLaw,
      sub_eq_add_neg]
  rw [hchange]
  rw [hp, hm]
  calc
    ((∑ i, (q i/2)*diagonal (νp t) i) -
        (∑ i, (q i/2)*diagonal (νm t) i))/2 =
      ∑ i, q i * ((diagonal (νp t) i-diagonal (νm t) i)/4) := by
        calc
          _ = ((∑ i, (q i/2)*diagonal (νp t) i) -
              (∑ i, (q i/2)*diagonal (νm t) i)) * (1/2) := by ring
          _ = (∑ i, ((q i/2)*diagonal (νp t) i -
              (q i/2)*diagonal (νm t) i)) * (1/2) := by rw [Finset.sum_sub_distrib]
          _ = ∑ i, (((q i/2)*diagonal (νp t) i -
              (q i/2)*diagonal (νm t) i) * (1/2)) := by rw [Finset.sum_mul]
          _ = ∑ i, q i * ((diagonal (νp t) i-diagonal (νm t) i)/4) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ = ∑ i, q i * J z v t i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hresp i]
      ring

theorem pool_change_quad_eq_Jpool {ι : Type*} [Fintype ι]
    (A : Cloud ι d) (hd : 2 ≤ d) (hs : Standard A.start) (hr : Rich A.start)
    (k : Fin d) (q : Space d) (t : ℝ) (ht : 0 ≤ t) :
    ∑ a, A.p a * change A.start (A.z a) (Shift.off k (A.z a)) t (quad q) 1 =
      ∑ i, q i * Jpool A.start k t i := by
  let r : ι → Space d := fun a i => A.z a i * Shift.off k (A.z a) i
  let p : Space d := fun i => if i = k then 0 else diagonal A.start i
  have hprod (a : ι) (i : Fin d) :
      A.z a i * Shift.off k (A.z a) i =
        if i = k then 0 else (A.z a i)^2 := by
    by_cases hik : i = k
    · subst i
      rw [Shift.off_axis]
      simp
    · have hcoord : Shift.off k (A.z a) i = A.z a i := by
        simp [Shift.off, Landau.Velocity.e, Ne.symm hik]
      rw [hcoord]
      simp [hik]
      ring
  have hcoord (i : Fin d) : (∑ a, A.p a * r a i) = p i := by
    by_cases hik : i = k
    · subst i
      simp [p, r, hprod]
    · have hsumsq : (∑ a, A.p a * (A.z a i)^2) = diagonal A.start i :=
        (A.diagonal_start i).symm
      simp [p, hik]
      rw [← hsumsq]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [r]
      rw [hprod a i]
      simp [hik]
  have hvec : (fun i => ∑ a, A.p a * r a i) = p := by
    funext i
    exact hcoord i
  have hpool : ∀ i, Jpool A.start k t i = J p (fun _ => 1) t i := by
    intro i
    simp [Jpool, J, p]
  have hJagg : ∀ i, (∑ a, A.p a *
      J (A.z a) (Shift.off k (A.z a)) t i) = J p (fun _ => 1) t i := by
    intro i
    calc
      ∑ a, A.p a * J (A.z a) (Shift.off k (A.z a)) t i =
          ∑ a, A.p a * J (r a) (fun _ => 1) t i := by
            apply Finset.sum_congr rfl
            intro a ha
            simp only [J, r, mul_one]
      _ = J (fun j => ∑ a, A.p a * r a j) (fun _ => 1) t i :=
            weighted_J A.p r t i
      _ = J p (fun _ => 1) t i := by rw [hvec]
  calc
    ∑ a, A.p a * change A.start (A.z a) (Shift.off k (A.z a)) t (quad q) 1 =
        ∑ a, A.p a * (∑ i, q i * J (A.z a) (Shift.off k (A.z a)) t i) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [change_quad_eq_J hd hs hr (A.z a) (Shift.off k (A.z a)) q t ht]
    _ = ∑ i, q i * (∑ a, A.p a * J (A.z a) (Shift.off k (A.z a)) t i) := by
      calc
        _ = ∑ a, ∑ i, A.p a * (q i * J (A.z a) (Shift.off k (A.z a)) t i) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
        _ = ∑ i, ∑ a, A.p a * (q i * J (A.z a) (Shift.off k (A.z a)) t i) :=
          Finset.sum_comm
        _ = ∑ i, q i * (∑ a, A.p a * J (A.z a) (Shift.off k (A.z a)) t i) := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            ∑ a, A.p a * (q i * J (A.z a) (Shift.off k (A.z a)) t i) =
                ∑ a, q i * (A.p a * J (A.z a) (Shift.off k (A.z a)) t i) := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  ring
            _ = q i * (∑ a, A.p a * J (A.z a) (Shift.off k (A.z a)) t i) :=
                (Finset.mul_sum ..).symm
    _ = ∑ i, q i * Jpool A.start k t i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hJagg i, ← hpool i]

end Ray
end Dual
end
end Landau.Sharp
