module
public import Sharp.ChordWidths
public import Sharp.ChordKernel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable {δ : ℝ}

def upperWidth (d : ℕ) (t : ℝ) := bandClock d ((d:ℝ)/order d) t

theorem drift_pos (hd : 2 ≤ d) (ht : 0 < t) : 0 < driftWidth d t := by
  simpa only [band_expansion,one_mul,zero_mul,add_zero,add_sub_cancel_left] using
    width_sub_pos hd zero_lt_one ht

theorem upper_eq (hd : 2 ≤ d) (t : ℝ) :
    upperWidth d t = scale t + driftWidth d t / order d := by
  have h := order_pos hd
  unfold upperWidth
  rw [band_expansion]
  have hd' : (d:ℝ) = order d + 1 := by unfold order; ring
  rw [hd']
  unfold driftWidth
  field_simp
  ring

theorem upper_pos (hd : 2 ≤ d) (ht : 0 < t) : 0 < upperWidth d t := by
  rw [upper_eq hd]
  exact add_pos (scale_range ht).1 (div_pos (drift_pos hd ht) (order_pos hd))

theorem cold_identity (hd : 2 ≤ d) (hδ : MinDiffusion μ δ) (ht : 0 < t) (i : Fin d) :
    order d * bandClock d δ t * (upperWidth d t * chordInfo μ δ ((d:ℝ)/order d) t i - 1) =
      driftWidth d t-angularWidth d t + angularWidth d t * diagonal μ i := by
  have h := order_pos hd
  have ha := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  have hb := upper_pos hd ht
  unfold chordInfo
  change order d * bandClock d δ t * (upperWidth d t * ((bandClock d δ t +
    upperWidth d t - meanWidth μ t i) / (bandClock d δ t * upperWidth d t)) - 1) = _
  calc
    _ = order d * (upperWidth d t - meanWidth μ t i) := by field_simp; ring
    _ = _ := by
      rw [upper_eq hd]
      unfold meanWidth offset diffusivity
      field_simp
      unfold order
      ring

theorem cold_bound (hd : 2 ≤ d) (hδ : MinDiffusion μ δ) (ht : 0 < t)
    (i : Fin d) (hc : diagonal μ i ≤ order d * δ) :
    upperWidth d t * chordInfo μ δ ((d:ℝ)/order d) t i ≤
      2-(1-1/(2*order d))*(fisherClock d t / bandClock d δ t) := by
  have h := order_pos hd
  have ha := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  have he := cold_identity hd hδ ht i
  have h₁ := angular_gap hd ht.le
  have h₂ := calc
    angularWidth d t * diagonal μ i ≤ angularWidth d t * (order d * δ) :=
      mul_le_mul_of_nonneg_left hc (angular_nonneg hd ht.le)
    _ ≤ driftWidth d t * (order d * δ) :=
      mul_le_mul_of_nonneg_right (sub_nonneg.mp h₁.1) (mul_nonneg h.le hδ.1)
  apply (mul_le_mul_iff_right₀ (mul_pos h ha)).mp
  have hx : order d * bandClock d δ t * ((1-1/(2*order d)) *
      (fisherClock d t / bandClock d δ t)) = order d * fisherClock d t - fisherClock d t / 2 := by
    field_simp
  rw [mul_sub,hx]
  linear_combination he + h₁.2 + h₂ - order d * band_expansion d δ t

#print axioms cold_identity
#print axioms cold_bound

end Chord

end
end Landau.Sharp
