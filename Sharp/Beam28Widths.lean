module
public import Sharp.Beam28Data
public import Sharp.ChordWidths
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Two

def retained (d : ℕ) (t : ℝ) := Real.exp (-(Chord.damp d)*t)

theorem scale_eq (t : ℝ) : scale t = Axial.s (Axial.timeX t) := by
  rw [Axial.s,unit_eq]
  rfl

theorem drift_eq (d : ℕ) (t : ℝ) :
    Chord.driftWidth d t = Axial.drift (order d) (thermalFactor d t) (Axial.timeX t) := by
  rw [Chord.driftWidth_eq,Axial.drift,unit_eq]
  unfold Axial.n
  rw [show (2:ℝ)*(1+1/order d)-1 = 1+2/order d by ring]

theorem low_eq (d : ℕ) (t : ℝ) :
    bandClock d 0 t = Axial.low (order d) (thermalFactor d t) (Axial.timeX t) := by
  rw [Axial.low,← scale_eq,← drift_eq,Chord.band_expansion,Chord.driftWidth]
  ring

theorem high_eq (hd : 2 ≤ d) (t : ℝ) :
    bandClock d ((d:ℝ)/order d) t =
      Axial.high (order d) (thermalFactor d t) (Axial.timeX t) := by
  have hq := order_pos hd
  rw [Axial.high,← scale_eq,← drift_eq,Chord.band_expansion,order_eq,Chord.driftWidth]
  field_simp
  ring

theorem angular_eq (hd : 2 ≤ d) (t : ℝ) :
    Chord.angularWidth d t = Axial.moment (order d) (thermalFactor d t) (retained d t) := by
  have hq := order_pos hd
  unfold Chord.angularWidth Axial.moment retained Axial.n
  rw [add_sub_cancel_left]
  field_simp

theorem AxialData.offsets {k : Fin d} (h : AxialData μ k) (hd : 2 ≤ d)
    (hs : Standard μ) :
    Chord.offset μ = axis k (-1) (1/order d) := by
  have hq := order_pos hd
  funext i
  unfold Chord.offset diffusivity axis
  split
  · next hi =>
    subst i
    rw [show Velocity.diagonal μ k = (d:ℝ) from h]
    ring
  next hi =>
    rw [h.cold hs hi,order_eq]
    field_simp
    ring

#print axioms angular_eq
#print axioms AxialData.offsets

end Dual

end
end Landau.Sharp
