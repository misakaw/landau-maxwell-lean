module
public import Sharp.Beam28Widths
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

variable {k : Fin d}

theorem AxialData.excess (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ) (t : ℝ) :
    (fun i => chordInfo μ 0 ((d:ℝ)/order d) t i - 1/clockVar μ t i) = axis k
      (Axial.U (order d) (thermalFactor d t) (retained d t) (Axial.timeX t))
      (Axial.V (order d) (thermalFactor d t) (retained d t) (Axial.timeX t)) := by
  funext i
  rw [chordInfo,low_eq,high_eq hd,Chord.meanWidth,scale_eq,angular_eq hd,h.offsets hd hs,h.var hs]
  unfold axis
  split
  · unfold Axial.U
    unfold Axial.low
    ring
  unfold Axial.V
  unfold Axial.high
  ring

theorem AxialData.weight_error (h : AxialData μ k) (hd : 2 ≤ d) (hs : Standard μ)
    (t P Q a : ℝ) :
    (∑ i, (chordInfo μ 0 ((d:ℝ)/order d) t i - 1/clockVar μ t i) * axis k P Q i /
      axis k a ((1-a)/order d) i) =
    Axial.U (order d) (thermalFactor d t) (retained d t) (Axial.timeX t)*P/a +
      (order d)^2 * Axial.V (order d) (thermalFactor d t) (retained d t) (Axial.timeX t)*Q/(1-a) := by
  let U := Axial.U (order d) (thermalFactor d t) (retained d t) (Axial.timeX t)
  let V := Axial.V (order d) (thermalFactor d t) (retained d t) (Axial.timeX t)
  have he (i : Fin d) : chordInfo μ 0 ((d:ℝ)/order d) t i - 1/clockVar μ t i =
      axis k U V i := congrFun (h.excess hd hs t) i
  have hh (i : Fin d) :
      axis k U V i * axis k P Q i / axis k a ((1-a)/order d) i =
      axis k (U*P/a) (V*Q/((1-a)/order d)) i := by
    unfold axis
    split <;> rfl
  simp only [he,hh,axis_sum]
  change U*P/a + order d*(V*Q/((1-a)/order d)) = U*P/a+(order d)^2*V*Q/(1-a)
  rw [div_div_eq_mul_div]
  ring

#print axioms AxialData.weight_error

end Dual

end
end Landau.Sharp
