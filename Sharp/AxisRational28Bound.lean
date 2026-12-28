module
public import Sharp.AxisRational28Integral
public import Sharp.SpeedIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {d : ℕ} {μ : Measure (Space d)}

namespace Speed

theorem rational_budget_integral {t r : ℝ} (hr : 0 ≤ r) (i : Fin d)
    (g H : ℝ) :
    (∫ x in (0:ℝ)..1, budget μ i g t H (rationalQ r x) x) =
      bound μ i g t H (rationalK r) := by
  have hbase : IntervalIntegrable (budget μ i g t H 0) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold budget ceiling; fun_prop) _ _
  have hextra : IntervalIntegrable
      (fun x : ℝ => relaxationRate d*x/2*rationalQ r x) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold rationalQ rationalG; fun_prop) _ _
  have hdec (x : ℝ) :
      budget μ i g t H (rationalQ r x) x =
        budget μ i g t H 0 x+relaxationRate d*x/2*rationalQ r x := by
    unfold budget
    ring
  have hmix :
      (∫ x in (0:ℝ)..1, relaxationRate d*x/2*rationalQ r x) =
        relaxationRate d/4*rationalK r := by
    calc
      (∫ x in (0:ℝ)..1, relaxationRate d*x/2*rationalQ r x) =
          relaxationRate d/4*(∫ x in (0:ℝ)..1, 2*x*rationalQ r x) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro x hx
        ring
      _ = relaxationRate d/4*rationalK r := by
        rw [rationalQ_integral hr]
  calc
    (∫ x in (0:ℝ)..1, budget μ i g t H (rationalQ r x) x) =
        (∫ x in (0:ℝ)..1, budget μ i g t H 0 x) +
          (∫ x in (0:ℝ)..1, relaxationRate d*x/2*rationalQ r x) := by
      rw [← intervalIntegral.integral_add hbase hextra]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      intro x hx
      exact hdec x
    _ = bound μ i g t H (rationalK r) := by
      rw [budget_integral μ i g t H 0,hmix]
      unfold bound
      ring

theorem clock_axis_bound_rational (hd : 2 ≤ d) (hs : Standard μ)
    {t : ℝ} (ht : 0 < t) (i : Fin d) {δ : ℝ}
    (hδeq : diffusivity μ i=δ) (hδ1 : δ≤1) :
    clockCoordSpeed hd hs i t ≤
      bound μ i (clockAxisG d) t (order d)
        (rationalK (δ/(relaxationRate d*t))) := by
  let r : ℝ := δ/(relaxationRate d*t)
  have hq : 0 ≤ r := by
    dsimp [r]
    have hL := relaxationRate_pos hd
    exact div_nonneg (hδeq ▸ hs.diffusivity_nonneg hd i)
      (mul_nonneg hL.le ht.le)
  have hg : 0 ≤ clockAxisG d := by
    have horder := order_pos hd
    unfold clockAxisG
    positivity
  have hH : 0 ≤ order d := order_pos hd |>.le
  have hdiag : diagonal μ i-1 ≤ order d := by
    have hdim : (d:ℝ)=order d+1 := by simp [order]
    linarith [diagonal_le_dim hs i]
  have hJ (j : Fin d) : IntervalIntegrable
      (clockAxisJ μ j t) volume 0 1 :=
    clockAxisJ_intervalIntegrable hd hs j ht
  have he (j : Fin d) (x : ℝ) :
      clockAxisJ μ j t x =
        2*Real.exp (2*clockAxisG d*t*(x-1))*
          (((1/(2*Real.sqrt t)+clockAxisG d*(x-1)*Real.sqrt t)*
              Real.sqrt (prescribed μ (t*x) j)+
              Real.sqrt t*clockRootD μ j t x)^2+
            (x-1)*prescribed μ (t*x) j/(2*order d)) := rfl
  let C := Real.exp (-2*clockAxisG d*t)*
    (clockAxisG d^2-1/(2*order d*t))*(diagonal μ i-1)
  let R := fun x : ℝ =>
    clockAxisJ μ i t x-(∑ j,clockAxisJ μ j t x)/(d:ℝ)
  let F := fun x : ℝ => clockEnergy μ t x/(d:ℝ)+C+R x
  let B := fun x : ℝ =>
    budget μ i (clockAxisG d) t (order d) (rationalQ r x) x
  have hsum : IntervalIntegrable (fun x : ℝ => ∑ j,clockAxisJ μ j t x)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (integrable_finsetSum _ (fun j _ =>
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hJ j)))
  have hrest : IntervalIntegrable R volume 0 1 :=
    (hJ i).sub (hsum.div_const (d:ℝ))
  have hF : IntervalIntegrable F volume 0 1 :=
    (((clockEnergy_int hd hs ht).div_const (d:ℝ)).add
      intervalIntegrable_const).add hrest
  have hB : IntervalIntegrable B volume 0 1 :=
    Continuous.intervalIntegrable (by
      unfold B budget ceiling rationalQ rationalG clockAxisG
      fun_prop) _ _
  have hpoint (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : F x ≤ B x := by
    dsimp only [F,C,R,B]
    rw [raw_repr hd hs ht hx.1 i (J := fun j => clockAxisJ μ j t x)
      (g := clockAxisG d) (fun j => he j x)]
    exact budget_bound hd hs ht hx hg i hH hdiag
      (hot_factor_rational hd hs ht i hδeq hδ1 rfl x hx)
  have hmono := intervalIntegral.integral_mono_on zero_le_one hF hB
    (fun x hx => hpoint x hx)
  have hBudget := rational_budget_integral (d := d) (μ := μ) (t := t) hq i
    (clockAxisG d) (order d)
  have hFcalc :
      (∫ x in (0:ℝ)..1, F x) =
        clockSpeedSq μ t/(d:ℝ)+
          Real.exp (-2*clockAxisG d*t)*
            (clockAxisG d^2-1/(2*order d*t))*(diagonal μ i-1)+
          ∫ x in (0:ℝ)..1,
            clockAxisJ μ i t x-(∑ j,clockAxisJ μ j t x)/(d:ℝ) := by
    unfold F C R
    rw [intervalIntegral.integral_add
      (((clockEnergy_int hd hs ht).div_const (d:ℝ)).add intervalIntegrable_const)
      hrest,
      intervalIntegral.integral_add
        ((clockEnergy_int hd hs ht).div_const (d:ℝ)) intervalIntegrable_const,
      intervalIntegral.integral_const,intervalIntegral.integral_div]
    simp [clockSpeedSq]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    rfl
  calc
    clockCoordSpeed hd hs i t =
        clockSpeedSq μ t/(d:ℝ)+
          Real.exp (-2*clockAxisG d*t)*
            (clockAxisG d^2-1/(2*order d*t))*(diagonal μ i-1)+
          ∫ x in (0:ℝ)..1,
            clockAxisJ μ i t x-(∑ j,clockAxisJ μ j t x)/(d:ℝ) :=
      clockCoordSpeed_explicit hd hs i ht
    _ = ∫ x in (0:ℝ)..1, F x := hFcalc.symm
    _ ≤ ∫ x in (0:ℝ)..1, B x := hmono
    _ = bound μ i (clockAxisG d) t (order d)
        (rationalK (δ/(relaxationRate d*t))) := by
          simpa [B,r] using hBudget

#print axioms rational_budget_integral
#print axioms clock_axis_bound_rational

end Speed
end
end Landau.Sharp
