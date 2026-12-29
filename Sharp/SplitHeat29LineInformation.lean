module
public import Sharp.SplitHeat29LineTerms
public import Sharp.ChordSlopes
public import Sharp.Beam28Widths
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Dual
namespace SplitHeat
namespace BeamModel

open Chord
variable {d : ℕ} {t : ℝ}

theorem infoCold_eq (hd : 2 ≤ d) (t : ℝ) :
    infoCold d t =
      (bandClock d 0 t + (Chord.driftWidth d t-Chord.angularWidth d t)/order d) /
        (bandClock d 0 t * bandClock d ((d:ℝ)/order d) t) := by
  unfold infoCold Line.V Axial.V
  rw [← Dual.low_eq d t, ← Dual.high_eq hd t, ← Dual.drift_eq d t,
    ← Dual.angular_eq hd t]
  ring

theorem info_scale (hd : 2 ≤ d) :
    Tendsto (fun t => t * infoCold d t) (𝓝[>] (0:ℝ))
      (𝓝 (1/(4*Axial.n (order d))+1/4)) := by
  have hN : Tendsto
      (fun t => (bandClock d 0 t +
        (Chord.driftWidth d t-Chord.angularWidth d t)/order d) / t^2)
      (𝓝[>] (0:ℝ))
      (𝓝 (relaxationRate d + (relaxationRate d/2)/order d)) := by
    have h := (Chord.fisher_slope hd).add ((Chord.gap_slope hd).div_const (order d))
    refine h.congr' ?_
    filter_upwards with t
    rw [bandClock]
    ring
  have hDen : Tendsto
      (fun t => (bandClock d 0 t/t^2) *
        (bandClock d ((d:ℝ)/order d) t/t))
      (𝓝[>] (0:ℝ)) (𝓝 (relaxationRate d*(2*((d:ℝ)/order d)))) := by
    have h := (Chord.fisher_slope hd).mul (Chord.upper_slope hd)
    simpa [Chord.upperWidth, bandClock] using h
  have hr : 0 < relaxationRate d := relaxationRate_pos hd
  have hq : 0 < order d := order_pos hd
  have hc : relaxationRate d*(2*((d:ℝ)/order d)) ≠ 0 := by positivity
  have hq' : order d ≠ 0 := hq.ne'
  have hquot := hN.div hDen hc
  have hconst : (relaxationRate d + (relaxationRate d/2)/order d) /
      (relaxationRate d*(2*((d:ℝ)/order d))) =
        1/(4*Axial.n (order d))+1/4 := by
    have hde : (d:ℝ) = order d + 1 := by simp [order]
    rw [hde]
    unfold Axial.n relaxationRate
    field_simp [hq.ne']
    ring_nf
  rw [hconst] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ne_of_gt ht
  rw [infoCold_eq hd t]
  dsimp
  have hb : bandClock d 0 t ≠ 0 :=
    (bandClock_pos_of_pos hd le_rfl zero_le_one ht).ne'
  have hu : bandClock d ((d:ℝ)/order d) t ≠ 0 := (Chord.upper_pos hd ht).ne'
  field_simp [ht', hb, hu]

#print axioms infoCold_eq
#print axioms info_scale

end BeamModel
end SplitHeat
end Dual
end
end Landau.Sharp
