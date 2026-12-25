module
public import Sharp.SmallStrips

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem load_two {ν : Curve 2} {t δ x : ℝ} (hv : MomentFlow ν) (ht : 0 < t)
    (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hm : MinDiffusion (ν 0) δ) (hp : 0 < δ) (hz : δ ≤ 31/100)
    (hx : x ∈ Icc (0:ℝ) 1) (he : scale t = δ*x/2) :
    sliceCost ν n t ≤ (7/2)*x/(1+3/4*x) := by
  have hsrange := scale_range ht
  have hs : 0 < scale t := hsrange.1
  have hu : 0 < 1-scale t := sub_pos.mpr hsrange.2
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hdeltale : δ ≤ 1 := by linarith
  have hsmall : scale t ≤ 31/200 := by rw [he]; nlinarith
  have hH : (7:ℝ)/4 ≤ 1+2*(1-scale t)/3+(1-scale t)^2/3 := by
    nlinarith [sq_nonneg (1-scale t), hsrange.2]
  have hH' : (7:ℝ)/4 ≤ 1+2*(1-(1-Real.exp (-2*t)))/3+
      (1-(1-Real.exp (-2*t)))^2/3 := by simpa [scale] using hH
  let a : ℝ := δ+(1-δ)*scale t*(7/4)
  have ha : 0 < a := by dsimp [a]; positivity
  have hf : a*scale t ≤ bandClock 2 δ t := by
    rw [bandClock,(clocks_two t).1]
    dsimp [a]
    simp only [scale]
    have hfac : 0 ≤ (1-δ)*scale t := mul_nonneg (by linarith) hs.le
    have hHs := mul_le_mul_of_nonneg_right hH' (sq_nonneg (1-Real.exp (-2*t)))
    have hHs' := mul_le_mul_of_nonneg_left hHs (by linarith : 0 ≤ 1-δ)
    nlinarith [hHs']
  have hcost := band_cost hv ht n hr hm ha hf
  have hheat : heatRatio 2 t ≤ 2*(1-scale t) := by
    rw [(clocks_two t).2]
    nlinarith [sq_nonneg (1-scale t)]
  have hden : 0 < 1+(1-δ)*(7/8)*x := by
    have : 0 ≤ (1-δ)*(7/8)*x := mul_nonneg (mul_nonneg (by linarith) (by norm_num)) hx0
    linarith
  have hcross : (1-scale t)*(1+3/4*x) ≤ 1+(1-δ)*(7/8)*x := by
    rw [he]
    nlinarith [hH]
  have hratio : (1-scale t)/(1+(1-δ)*(7/8)*x) ≤ 1/(1+3/4*x) := by
    apply (div_le_div_iff₀ hden (by positivity : 0 < 1+3/4*x)).2
    nlinarith [hcross]
  have haeq : a = δ*(1+(1-δ)*(7/8)*x) := by
    dsimp [a]
    rw [he]
    ring
  have hmain : heatRatio 2 t*((3+1/(2*order 2))*scale t/a-5/2*scale t^2) ≤
      (7/2)*x/(1+3/4*x) := by
    have hpositive : 0 ≤ heatRatio 2 t := by rw [(clocks_two t).2]; positivity
    have hdrop : (3+1/(2*order 2))*scale t/a-5/2*scale t^2 ≤
        (7/2)*scale t/a := by norm_num [order]; positivity
    have hprod := mul_le_mul_of_nonneg_left hdrop hpositive
    have hcoef : 0 ≤ (7/2)*scale t/a := by positivity
    have hsimple : heatRatio 2 t*((7/2)*scale t/a) ≤ (7/2)*x/(1+3/4*x) := by
      calc
        heatRatio 2 t*((7/2)*scale t/a) ≤ 2*(1-scale t)*((7/2)*scale t/a) :=
          mul_le_mul_of_nonneg_right hheat hcoef
        _ = (7/2)*x*((1-scale t)/(1+(1-δ)*(7/8)*x)) := by
          rw [haeq, he]
          have hδ : δ ≠ 0 := ne_of_gt hp
          field_simp [hδ]
        _ ≤ (7/2)*x/(1+3/4*x) := by
          have hm := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (7/2)*x)
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hm
    exact hprod.trans hsimple
  exact hcost.trans hmain

theorem load_three {ν : Curve 3} {t δ x : ℝ} (hv : MomentFlow ν) (ht : 0 < t)
    (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hm : MinDiffusion (ν 0) δ) (hp : 0 < δ) (hz : δ ≤ 2/5)
    (hx : x ∈ Icc (0:ℝ) 1) (he : scale t = δ*x/(3/2)) :
    sliceCost ν n t ≤ (13/4)*x/(1+3/4*x) := by
  have hsrange := scale_range ht
  have hs : 0 < scale t := hsrange.1
  have hu : 0 < 1-scale t := sub_pos.mpr hsrange.2
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hdeltale : δ ≤ 1 := by linarith
  have hsmall : scale t ≤ 4/15 := by rw [he]; nlinarith
  have hH : (4:ℝ)/3 ≤ 1+(1-scale t)/2 := by linarith [hsmall]
  have hH' : (4:ℝ)/3 ≤ 1+(1-(1-Real.exp (-2*t)))/2 := by simpa [scale] using hH
  let a : ℝ := δ+(1-δ)*scale t*(4/3)
  have ha : 0 < a := by dsimp [a]; positivity
  have hf : a*scale t ≤ bandClock 3 δ t := by
    rw [bandClock,(clocks_three t).1]
    dsimp [a]
    simp only [scale]
    have hfac : 0 ≤ (1-δ)*scale t := mul_nonneg (by linarith) hs.le
    have hHs := mul_le_mul_of_nonneg_right hH' (sq_nonneg (1-Real.exp (-2*t)))
    have hHs' := mul_le_mul_of_nonneg_left hHs (by linarith : 0 ≤ 1-δ)
    nlinarith [hHs']
  have hcost := band_cost hv ht n hr hm ha hf
  have hheat : heatRatio 3 t ≤ (3/2)*(1-scale t) := by
    rw [(clocks_three t).2]
    nlinarith [sq_nonneg (1-scale t)]
  have hden : 0 < 1+(1-δ)*(8/9)*x := by
    have : 0 ≤ (1-δ)*(8/9)*x := mul_nonneg (mul_nonneg (by linarith) (by norm_num)) hx0
    linarith
  have hcross : (1-scale t)*(1+3/4*x) ≤ 1+(1-δ)*(8/9)*x := by
    rw [he]
    nlinarith [hH]
  have hratio : (1-scale t)/(1+(1-δ)*(8/9)*x) ≤ 1/(1+3/4*x) := by
    apply (div_le_div_iff₀ hden (by positivity : 0 < 1+3/4*x)).2
    nlinarith [hcross]
  have haeq : a = δ*(1+(1-δ)*(8/9)*x) := by
    dsimp [a]
    rw [he]
    ring
  have hmain : heatRatio 3 t*((3+1/(2*order 3))*scale t/a-5/2*scale t^2) ≤
      (13/4)*x/(1+3/4*x) := by
    have hpositive : 0 ≤ heatRatio 3 t := by rw [(clocks_three t).2]; positivity
    have hdrop : (3+1/(2*order 3))*scale t/a-5/2*scale t^2 ≤
        (13/4)*scale t/a := by norm_num [order]; positivity
    have hprod := mul_le_mul_of_nonneg_left hdrop hpositive
    have hcoef : 0 ≤ (13/4)*scale t/a := by positivity
    have hsimple : heatRatio 3 t*((13/4)*scale t/a) ≤ (13/4)*x/(1+3/4*x) := by
      calc
        heatRatio 3 t*((13/4)*scale t/a) ≤ (3/2)*(1-scale t)*((13/4)*scale t/a) :=
          mul_le_mul_of_nonneg_right hheat hcoef
        _ = (13/4)*x*((1-scale t)/(1+(1-δ)*(8/9)*x)) := by
          rw [haeq, he]
          have hδ : δ ≠ 0 := ne_of_gt hp
          field_simp [hδ]
        _ ≤ (13/4)*x/(1+3/4*x) := by
          have hm := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (13/4)*x)
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hm
    exact hprod.trans hsimple
  exact hcost.trans hmain

end
end Landau.Sharp
