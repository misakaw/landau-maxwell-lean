module
public import Sharp.Vista29Widths
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle Dual.SplitHeat.BeamModel Landau.Dynamics Landau.Velocity.Walk
variable {t j a b δ : ℝ}

/-- Terminal upper variance under the averaged cold prescription. -/
def cap (d : ℕ) (δ t : ℝ) :=
  scale t+beta d*(1-δ)*Chord.driftWidth d t

theorem cap_le (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/10)
    (hδ : δ ∈ Icc 0 (scale t)) : cap d δ t ≤ (1+beta d)*scale t := by
  have hj := (small hd).1
  have hs := (width_caps hd ht hy hδ.1).1
  have h : (1-δ)*Chord.driftWidth d t ≤ scale t :=
    (mul_le_of_le_one_left hs.1 (sub_le_self _ hδ.1)).trans hs.2
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left h hj.le]

theorem cap_lower (hd : 4 ≤ d) (ht : 0 < t)
    (hδ : δ ∈ Icc 0 (scale t)) :
    (1+beta d)*scale t*damp (1+beta d) t ≤ cap d δ t := by
  let k := beta d
  have hj : k ∈ Ioc (0:ℝ) (1/3) := small hd
  have hs := positive ht
  have hu := remaining t
  have hl : 0 ≤ 1-δ := by linarith only [hδ.2,hu]
  have he : damp (1+k) t*(1-scale t) ≤ damp (1+2*k) t := by
    rw [← damp_one,damp_add]
    apply damp_mono ht.le
    linarith only [hj.2]
  have hu₀ : damp (1+k) t ≤ 1-scale t := by
    rw [← damp_one]
    exact damp_mono ht.le (le_add_of_nonneg_right hj.1.le)
  have hu₁ : damp (1+2*k) t ≤ 1 :=
    (damp_mono ht.le (show 1 ≤ 1+2*k by linarith only [hj.1])).trans
      (by rw [damp_one]; linarith only [hs])
  have hq : damp (1+k) t-(1-δ)*damp (1+2*k) t ≤ 2*scale t := by
    linarith only [he,mul_le_mul_of_nonneg_right hδ.2 (damp_pos (1+2*k) t).le,
      mul_le_mul_of_nonneg_left hu₁ hs.le,
      mul_le_mul_of_nonneg_left (hu₀.trans (sub_le_self _ hs.le)) hs.le]
  have hq' : (1+k)*damp (1+k) t ≤ 1+k*(1-δ)*damp (1+2*k) t := by
    linarith only [hu₀,mul_le_mul_of_nonneg_left hq hj.1.le,
      mul_le_mul_of_nonneg_right hj.2 hs.le,hs]
  change (1+k)*scale t*damp (1+k) t ≤ scale t+k*(1-δ)*Chord.driftWidth d t
  linarith only [mul_le_mul_of_nonneg_left (width_low (d:=d) (by omega) t)
    (mul_nonneg hj.1.le hl),mul_le_mul_of_nonneg_right hq' hs.le]

theorem frame_precision (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/10)
    (hδ : δ ∈ Icc 0 (scale t)) :
    damp (1-beta d) t * clock (beta d) t * cap d δ t ≤ bandClock d δ t := by
  have hj := Ioc_subset_Icc_self (small hd)
  have hs := positive ht
  have hc := hs.trans_le (clock_bounds ht hj).1
  have hm : 0 ≤ 1-scale t/4 := by linarith only [hy]
  have h₀ := damp_pos (1-beta d) t
  have h₁ := hj.1
  refine le_trans ?_ (width_caps hd ht hy hδ.1).2
  linarith only [mul_le_mul_of_nonneg_left (cap_le hd ht hy hδ) (mul_pos h₀ hc).le,
    mul_le_mul_of_nonneg_right (clock_shrink ht hj)
      (show 0 ≤ (1+beta d)*scale t by positivity)]

#print axioms cap_lower
#print axioms frame_precision

end Vista
end
end Landau.Sharp
