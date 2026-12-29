module
public import Sharp.SplitHeat29TangentBase
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

def infoSlope (d : ℕ) (s : ℝ) :=
  (Chord.angularWidth d s/order d)/(bandClock d 0 s * bandClock d ((d:ℝ)/order d) s)

theorem low_width (d : ℕ) (s : ℝ) : bandClock d 0 s = fisherClock d s := by
  simp [Chord.band_expansion]

theorem info_affine (hd : 2 ≤ d) (μ : Measure (Space d)) (i : Fin d) (s : ℝ) :
    chordInfo μ 0 ((d:ℝ)/order d) s i =
      infoCold d s+Velocity.diagonal μ i*infoSlope d s := by
  have hq := order_pos hd
  have he : Chord.offset μ i = (1-Velocity.diagonal μ i)/order d := by
    unfold Chord.offset diffusivity
    field_simp
    unfold order
    ring
  rw [chordInfo,Chord.meanWidth,he,infoSlope,infoCold_eq hd]
  have hh : bandClock d ((d:ℝ)/order d) s = scale s+Chord.driftWidth d s/order d := by
    rw [Chord.band_expansion,show (d:ℝ) = order d+1 by simp [order] ]
    unfold Chord.driftWidth
    field_simp
    ring
  rw [hh]
  ring

theorem info_upper (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < s) (i : Fin d) :
    chordInfo μ 0 ((d:ℝ)/order d) s i ≤ 1/bandClock d 0 s := by
  have ha := Chord.angular_nonneg hd ht.le
  have hh := (Chord.angular_gap hd ht.le).1
  have hm : bandClock d 0 s ≤ Chord.meanWidth μ s i := by
    rw [low_width,Chord.meanWidth,Chord.offset]
    unfold Chord.driftWidth at hh
    linarith only [hh,mul_nonneg ha (hs.diffusivity_nonneg hd i)]
  have hl := bandClock_pos_of_pos hd (δ:=0) le_rfl zero_le_one ht
  have hu : 0 < bandClock d ((d:ℝ)/order d) s := Chord.upper_pos hd ht
  unfold chordInfo
  field_simp
  linarith

#print axioms info_affine
#print axioms info_upper

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
