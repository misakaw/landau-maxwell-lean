module
public import Sharp.PlaneTilt28Shift
public import Sharp.PlaneTilt28Single
public import Sharp.PlaneTilt28Size
public import Sharp.ShiftMain28
public import Sharp.BlurEdge28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBox

open PlaneAxis
variable {ξ : Curve 2}

theorem from_scale_margin (ht : 0 < t)
    (h : scale t * dissipationAt ξ t ≤
      3 * u t - u t * (scale t * (21/100 - scale t/4))) :
    ScaledD ξ t ≤ 3 - scale t * (21/100 - scale t/4) := by
  have he : u t * Real.exp (2*t) = 1 := by
    rw [u, ← Real.exp_add, show -2*t + 2*t = 0 by ring, Real.exp_zero]
  have hr : u t * (Real.exp (2*t)-1) = scale t := by
    rw [mul_sub, he, mul_one]
    rfl
  apply le_of_mul_le_mul_left _ (interval ht).1
  rw [ScaledD, ← mul_assoc, hr]
  calc
    scale t * dissipationAt ξ t ≤
        3*u t - u t*(scale t*(21/100-scale t/4)) := h
    _ = u t * (3-scale t*(21/100-scale t/4)) := by ring

end PlaneBox

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat
open Landau.Dynamics Landau.Velocity.Atom

variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {j : Fin 2}
variable {x y : ℝ}
variable {ξ : Curve 2}

theorem first_threshold (ht : 0 < t) (hd : Sector (u t) (scale t) y)
    (v : Space 2) :
    (1/20) * (r2 (Shift.off j v) / t) ≤
      r2 (Shift.off j v) /
        (scale t * ((1+u t) * hotWidth (u t) y)) := by
  have hx := (scale_range ht).1
  have hw : 0 < (1+u t)*hotWidth (u t) y :=
    mul_pos (by linarith [(interval ht).1]) hd.1.positive.1
  have hden : 0 < scale t*((1+u t)*hotWidth (u t) y) := mul_pos hx hw
  have hden' : scale t*((1+u t)*hotWidth (u t) y) ≤ 20*t := by
    calc
      scale t*((1+u t)*hotWidth (u t) y) ≤
          (2*t)*(26/5) := by
        calc
          scale t*((1+u t)*hotWidth (u t) y) ≤
              (2*t)*((1+u t)*hotWidth (u t) y) :=
            mul_le_mul_of_nonneg_right (Shift.scale_top t) hw.le
          _ ≤ (2*t)*(26/5) :=
            mul_le_mul_of_nonneg_left (PlaneTilt.width hd) (by linarith [ht])
      _ ≤ 20*t := by nlinarith [ht]
  have hc : 1/(20*t) ≤
      1/(scale t*((1+u t)*hotWidth (u t) y)) := by
    exact one_div_le_one_div_of_le hden hden'
  have hv := r2_nonneg (Shift.off j v)
  calc
    (1/20)*(r2 (Shift.off j v)/t) =
        r2 (Shift.off j v)/(20*t) := by field_simp
    _ = r2 (Shift.off j v) * (1/(20*t)) := by ring
    _ ≤ r2 (Shift.off j v) *
        (1/(scale t*((1+u t)*hotWidth (u t) y))) :=
          mul_le_mul_of_nonneg_left hc hv
    _ = r2 (Shift.off j v) /
        (scale t*((1+u t)*hotWidth (u t) y)) := by ring

theorem derivative_margin (ht : 0 < t) (hd : Sector (u t) (scale t) y)
    (hs : Standard A.start) (hj : scale t*y = diffusivity A.start j)
    (hr : Shift.Rays A.start j t (1/20)) :
    deriv (Shift.cloudEnergy A j t) 1 ≤
      allowance (u t) (scale t) y -
        scale t*(21/100-scale t/4) := by
  have hcut : t ≤ 1/2 := (heading hd).1.trans cutoff_upper
  have hx := (scale_range ht).1
  have hmargin : 0 ≤ scale t*(21/100-scale t/4) := by
    have hsx := hd.2.1
    nlinarith [hx]
  have hbranch (k : ι) :
      deriv (Shift.dilation A.start j t (A.z k)) 1 ≤
        threshold j (u t) (scale t) y (A.z k) -
          scale t*(21/100-scale t/4)*share (A.z k) := by
    have hpoint := hr.dilation_bound ht (A.z k) zero_le_one
    have hcoeff := first_threshold (j:=j) ht hd (A.z k)
    have hfirst : (1/20)*(r2 (Shift.off j (A.z k))/t) ≤
        r2 (Shift.off j (A.z k)) /
          (scale t*((1+u t)*hotWidth (u t) y)) := hcoeff
    have hfirst' : (1/20)*1*(r2 (Shift.off j (A.z k))/t) ≤
        r2 (Shift.off j (A.z k)) /
          (scale t*((1+u t)*hotWidth (u t) y)) := by
      simpa only [mul_one] using hfirst
    have hmain : deriv (Shift.dilation A.start j t (A.z k)) 1 ≤
        r2 (Shift.off j (A.z k)) /
          (scale t*((1+u t)*hotWidth (u t) y)) := by
      exact hpoint.2.trans hfirst'
    unfold threshold
    nlinarith only [hmain]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hbranch k) (A.positive k).le
  have hthreshold := average_threshold (p:=u t) hs hx hj
  have hshare := average_share hs
  have hsum_eq :
      (∑ k, A.p k * (threshold j (u t) (scale t) y (A.z k) -
          scale t*(21/100-scale t/4)*share (A.z k))) =
        allowance (u t) (scale t) y - scale t*(21/100-scale t/4) := by
    calc
      _ = ∑ k, (A.p k*threshold j (u t) (scale t) y (A.z k) -
          scale t*(21/100-scale t/4)*(A.p k*share (A.z k))) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = (∑ k, A.p k*threshold j (u t) (scale t) y (A.z k)) -
          ∑ k, scale t*(21/100-scale t/4)*(A.p k*share (A.z k)) :=
        by rw [Finset.sum_sub_distrib]
      _ = (∑ k, A.p k*threshold j (u t) (scale t) y (A.z k)) -
          scale t*(21/100-scale t/4) * (∑ k, A.p k*share (A.z k)) := by
        rw [← Finset.mul_sum]
      _ = _ := by rw [hthreshold,hshare]; ring
  exact (average_speed hs ht hcut j).le.trans (hsum.trans_eq hsum_eq)

theorem shifted_gap (P : Experiment 2) (ht : 0 < t)
    (hd : Sector (u t) (scale t) y) (hn : MomentFlow ξ)
    (he : ξ 0 = A.start) (hs : Standard A.start)
    (hj : scale t*y = diffusivity A.start j)
    (hu : diffusivity A.start j < 1)
    (hr : Shift.Rays A.start j t (1/20)) :
    ScaledD ξ t ≤ 3-scale t*(21/100-scale t/4) := by
  have H := Blur.plane_data hs j hj (hj.symm ▸ hu)
  have hmargin : 0 ≤ scale t*(21/100-scale t/4) := by
    have hsx := hd.2.1
    have hx := (scale_range ht).1
    nlinarith [hx]
  have hscore :
      scale t * dissipationAt ξ t ≤
        3*u t - u t*(scale t*(21/100-scale t/4)) := by
    by_cases hz : diffusivity A.start j = 0
    · have hzero : diffusivity A.start j = 0 := hz
      have hj0 : 0 = diffusivity A.start j := hz.symm
      have hx := (scale_range ht).1
      have hy0 : y = 0 := by
        have hzy : scale t*y = 0 := by rw [hj,hz]
        nlinarith
      have hd0 : Sector (u t) (scale t) 0 := by simpa [hy0] using hd
      have hj0' : scale t*0 = diffusivity A.start j := by simpa [hy0] using hj
      have H0 : Blur.Interpolation (Moving.frame j) A.start
          (Real.sqrt (1-scale t*0)) (scale t*0) :=
        Blur.plane_data hs j hj0' (by norm_num)
      have Hzero : Blur.Interpolation (Moving.frame j) A.start
          (Real.sqrt (1-0)) 0 := by simpa only [mul_zero] using H0
      have hf := Blur.Plane.endpoint_price P ht Hzero hj0 hn he
        (Blur.Plane.heat (u t)) (clockProjection (Moving.frame j) t)
      obtain ⟨i,hi,hpair⟩ := Blur.Plane.pair_sum j
      rw [hpair] at hf
      have hk := mul_le_mul_of_nonneg_left hf (scale_range ht).1.le
      rw [mul_add] at hk
      have h₁ := hot_side ht hd0 H0 hj0' hi (error_range P ht hn he hs hu j)
      have h₂ := cold_side ht hd0 H0 hj0' hi (error_range P ht hn he hs hu i)
      have heff := effective hd0
      have hallow : allowance (u t) (scale t) 0 =
          scale t*(21/100-scale t/4) := by
        unfold allowance
        ring
      have hcomb : scale t*dissipationAt ξ t ≤
          warm (u t) (scale t) 0 (mode (u t) (scale t) 0) +
            cool (u t) (scale t) 0 := by
        have hcost : scale t*dissipationAt ξ t ≤
            scoreBill H0 j + scoreBill H0 i := by simpa [scoreBill] using hk
        exact hcost.trans (add_le_add h₁ h₂)
      rw [hallow] at heff
      nlinarith only [hcomb,heff]
    · have hdelta : 0 < diffusivity A.start j :=
        lt_of_le_of_ne (hs.diffusivity_nonneg le_rfl j) (Ne.symm hz)
      have hderiv := derivative_margin ht hd hs hj hr
      have hf := H.estimate P (hj.symm ▸ hdelta) ht
        ((heading hd).1.trans cutoff_upper) hn he j
        (Blur.Plane.heat (u t)) (clockProjection (Moving.frame j) t)
      obtain ⟨i,hi,hpair⟩ := Blur.Plane.pair_sum j
      rw [hpair] at hf
      have hk := mul_le_mul_of_nonneg_left hf (scale_range ht).1.le
      have hq : scale t*Blur.Plane.heat (u t) = u t :=
        mul_div_cancel₀ _ (scale_range ht).1.ne'
      rw [mul_add,mul_add,← mul_assoc (scale t) (Blur.Plane.heat _),hq] at hk
      have h₁ := hot_side ht hd H hj hi (error_range P ht hn he hs hu j)
      have h₂ := cold_side ht hd H hj hi (error_range P ht hn he hs hu i)
      have hderiv' := mul_le_mul_of_nonneg_left hderiv (interval ht).1.le
      have heff := effective hd
      have hcomb := hk.trans (add_le_add (add_le_add h₁ h₂) hderiv')
      nlinarith only [hcomb,heff]
  exact PlaneBox.from_scale_margin ht hscore

end PlaneTilt

end
end Landau.Sharp
