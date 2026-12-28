module
public import Sharp.Beam28Chord
public import Sharp.Mask28Actual
public import Sharp.AxialCap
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

theorem scale_upper (ht : 0 < t)
    (h : Axial.timeX t * dissipationAt ν t ≤
      (order d + 2)*Axial.timeX t*Axial.u (Axial.timeX t)/Axial.s (Axial.timeX t)) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hx := Axial.timeX_pos ht
  have hu := show 0 < Axial.u (Axial.timeX t) by rw [unit_eq];exact Real.exp_pos _
  have hs : 0 < Axial.s (Axial.timeX t) := by
    rw [Axial.s,unit_eq]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold ScaledD
  rw [← Axial.time_scale,div_mul_eq_mul_div,div_le_iff₀ hu]
  have hh := (le_div_iff₀ hs).mp h
  apply le_of_mul_le_mul_left _ hx
  rw [order_eq d]
  linarith only [hh]

variable {ι : Type*} [Fintype ι] [NeZero d] {A : Cloud ι d}

theorem AxialData.at_row (hv : MomentFlow ν) (he : ν 0 = A.start) (ht : 0 < t)
    (h : AxialData A.start k) (hr : Rich A.start) {P Q a p g : ℝ}
    (hc : Charges A.start (star k) t (axis k P Q))
    (hp : 0 < P) (hq : 0 < Q) (ha : 0 < a) (ha' : a < 1)
    (hb : Axial.Row (order d) (thermalFactor d t) (retained d t) (Axial.timeX t) P Q p g a) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have hd := hv.dim
  have ho := order_pos hd
  have hP (i : Fin d) : 0 < axis k P Q i := by
    unfold axis
    split
    · exact hp
    exact hq
  have hw (i : Fin d) : 0 < axis k a ((1-a)/order d) i := by
    unfold axis
    split
    · exact ha
    exact div_pos (sub_pos.mpr ha') ho
  have hw' : (∑ i, axis k a ((1-a)/order d) i) = 1 := by
    rw [axis_sum]
    field_simp
    ring
  have hh := (h.admissible hv he ht hr hc).bound hP _ hw hw' hb.margin
    ((h.weight_error hd hs t P Q a).le.trans hb.square.le)
  rw [h.alpha hd hs,axis_sum] at hh
  unfold Axial.L at hh
  apply scale_upper ht
  linarith only [hh]

#print axioms AxialData.at_row

end Dual

end
end Landau.Sharp
