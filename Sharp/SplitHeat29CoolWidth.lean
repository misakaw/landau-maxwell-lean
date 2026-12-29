module
public import Sharp.SplitHeat29RectangleInformation
public import Sharp.SplitHeat29ArcTime
public import Sharp.Pack29CoolEval
public import Sharp.ChordSplit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Cool
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreCool
open Rectangle Chord
variable {t j : ℝ}

theorem slower (ht : 0 < t) (hy : scale t ≤ 1/2) (hj : 0 ≤ j) :
    1-3*j*scale t/2 ≤ decay j t := by
  have hu : 2*t ≤ 3*scale t/2 := by
    refine (Arc.time_upper ht).trans ?_
    unfold Arc.curve
    have hz : Arc.bend (scale t)/Arc.box (scale t) ≤ scale t/2 := by
      rw [div_le_iff₀ (Arc.box_pos (sub_pos.mp (remaining t)))]
      unfold Arc.bend Arc.box
      have h : 0 ≤ 6-15*scale t+8*(scale t)^2 := by
        nlinarith only [hy,sq_nonneg (scale t-1/2)]
      linarith only [mul_nonneg (positive ht).le h]
    linarith only [hz]
  unfold decay
  linarith only [Real.add_one_le_exp (-(2*j)*t),mul_le_mul_of_nonneg_left hu hj]

theorem width_half (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/2) :
    driftWidth d t ^ 2 ≤ scale t * angularWidth d t := by
  have hd' : 2 ≤ d := by omega
  have hj := small hd
  have hs := positive ht
  have hu := remaining t
  have hp := hj.1
  have hf := mul_le_mul hj.2 hy hs.le (by norm_num)
  have hD : driftWidth d t ≤ (1-scale t)*scale t*(1-beta d*scale t) := by
    rw [Rectangle.drift hd',div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (quadratic ht (Ioc_subset_Icc_self hj)) hu.le]
  have h₀ := add_nonneg (angular_nonneg hd' ht.le) (angular_gap hd' ht.le).1
  have hd₀ : 0 ≤ driftWidth d t := by linarith only [h₀]
  have h₁ : beta d*scale t ≤ 1-decay (beta d) t := by
    linarith only [power_small (j:=beta d) ht ⟨hp.le,by linarith only [hj.2]⟩]
  have h₂ : (1-beta d*scale t)^2 ≤ decay (beta d) t := by
    have hh := mul_nonneg (mul_pos hp hs).le
      (show 0 ≤ 1/2-beta d*scale t by linarith only [hf])
    linarith only [hh,slower ht hy hp.le]
  apply le_trans (pow_le_pow_left₀ hd₀ hD 2)
  rw [angular hd',← mul_div_assoc,le_div_iff₀ hp]
  have he : 0 < decay (beta d) t := Real.exp_pos _
  calc
    _ = scale t*(1-scale t)^2*((1-beta d*scale t)^2*(beta d*scale t)) := by ring
    _ ≤ scale t*(1-scale t)^2*(decay (beta d) t*(1-decay (beta d) t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₁ (mul_pos hp hs).le he.le) (by positivity)
    _ = _ := by ring

#print axioms width_half

open Rectangle
variable {T δ a g : ℝ}
variable {i k : Fin d}

open Chord

theorem cold_info (hd : 4 ≤ d) (hm : Standard μ) (hk : diffusivity μ k = δ)
    (hδ : MinDiffusion μ δ) (ht : 0 < t) (hy : scale t ≤ 1/2) :
    (∑ i ∈ Finset.univ.erase k, chordInfo μ δ ((d:ℝ)/order d) t i) ≤
      order d / scale t := by
  have hd' : 2 ≤ d := by omega
  have hq := order_pos hd'
  have hs := positive ht
  have hl := bandClock_pos_of_pos hd' hδ.1 hδ.2.1 ht
  have he : upperWidth d t = scale t+driftWidth d t/order d := by
    rw [upperWidth,band_expansion,show (d:ℝ) = order d+1 by simp [order] ]
    unfold driftWidth
    field_simp
    ring
  apply (mul_le_mul_iff_right₀ (upper_pos hd' ht)).mp
  rw [cold_sum_eq hd' hm hδ hk ht,he]
  have h : bandClock d δ t = scale t-(1-δ)*driftWidth d t := by
    rw [band_expansion]
    unfold driftWidth
    ring
  have hw := mul_le_mul_of_nonneg_left (width_half hd ht hy) (sub_nonneg.mpr hδ.2.1)
  have hm' : (driftWidth d t-angularWidth d t+angularWidth d t*δ)/bandClock d δ t ≤
      driftWidth d t/scale t := by
    rw [div_le_div_iff₀ hl hs,h]
    linarith only [hw]
  refine (add_le_add le_rfl hm').trans (le_of_eq ?_)
  field_simp


#print axioms cold_info

end Cool

end SplitHeat
end Dual
end
end Landau.Sharp
