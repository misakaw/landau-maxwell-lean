module
public import Sharp.MovingPass
public import Sharp.HeatConvex
public import Sharp.ClockFraction
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Landau.Dynamics Landau.Velocity.Walk

variable {d : ℕ} {ν : Curve d} {t x δ m c : ℝ}

theorem moving_load (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hδ : MinDiffusion (ν 0) δ) (hp : 0 < δ)
    (he : m = 1/order d) (hm : m ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hc : c = 9/10 - m/20 + δ*(1-m)/(1+m))
    (htx : c*(1+m)*scale t = δ*x) :
    sliceCost ν n t ≤ x*startSource m x/(1+m) := by
  have hd := hv.dim
  have hq := order_pos hd
  have hy := heatRatio_pos hd t
  have hu := sub_nonneg.mpr hδ.2.1
  have hs := (scale_range ht).1
  let y := heatRatio d t
  let a := δ+(1-δ)*y*scale t
  have ha : 0 < a := by unfold a y; positivity
  have hf : a*scale t ≤ bandClock d δ t := by
    have hb : y*scale t^2 ≤ fisherClock d t := damped_clock hd ht.le
    change a*scale t ≤ (1-δ)*fisherClock d t + δ*scale t
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hb hu]
  have hn : (d:ℝ)/order d = 1+m := by rw [he]; field_simp; unfold order; ring
  have hh := heat_convex hd ht
  rw [← he, hn] at hh
  have h := clock_fraction hm ⟨hp,hδ.2.1⟩ hs hx hc htx hy hh
  apply (band_cost hv ht n hr hδ ha hf).trans
  apply le_trans _ (start_source hm hx)
  have hcoef : 1/(2*order d) = m/2 := by rw [he]; ring
  rw [hcoef]
  have hw : 0 ≤ 3+m/2 := by linarith [hm.1]
  have ht' : y*scale t/a ≤ x/(9/10-m/20+x) := h
  calc
    _ ≤ (3+m/2)*(y*scale t/a) := by
      unfold y
      rw [mul_sub]
      exact (sub_le_self _ (by positivity)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht' hw).trans_eq (by ring)

end
end Landau.Sharp
