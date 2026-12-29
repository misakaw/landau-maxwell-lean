module
public import Sharp.SplitHeat29RectanglePolynomial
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

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

theorem thermal_window (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/3) :
    thermalFactor d t ∈ Icc (poly (beta d) (1/4) (scale t))
      (poly (beta d) (1/10) (scale t)) := by
  have hb (s : ℝ) (hs : s ∈ Ioo 0 t) :=
    barriers (Ioc_subset_Icc_self (small hd))
      (s:=scale s) ⟨(positive hs.1).le,(increases hs.2.le).trans hy⟩
  have he := speed (d:=d) (by omega)
  constructor
  · refine compare ht (relaxationRate d) ?_ (poly_ode (beta d) (1/4)) (Chord.thermal_ode d) ?_
    · simp [poly,scale,thermalFactor]
    intro s hs
    rw [he]
    linarith only [(hb s hs).1]
  refine compare ht (relaxationRate d) ?_ (Chord.thermal_ode d) (poly_ode (beta d) (1/10)) ?_
  · simp [poly,scale,thermalFactor]
  intro s hs
  rw [he]
  linarith only [(hb s hs).2]

theorem interpolate (hj : 0 < j) (hs : 0 < s)
    (hv : z ∈ Icc (poly j (1/4) s) (poly j (1/10) s)) :
    ∃ w ∈ Icc (1/10:ℝ) (1/4), z = poly j w s := by
  have h : 0 < j*s^4 := by positivity
  refine ⟨(poly j 0 s-z)/(j*s^4),⟨?_,?_⟩,?_⟩
  · rw [le_div_iff₀ h]
    unfold poly at *
    linarith only [hv.2]
  · rw [div_le_iff₀ h]
    unfold poly at *
    linarith only [hv.1]
  unfold poly
  field_simp
  ring

theorem parameter (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/3) :
    ∃ w ∈ Icc (1/10:ℝ) (1/4), thermalFactor d t = poly (beta d) w (scale t) :=
  interpolate (small hd).1 (positive ht) (thermal_window hd ht hy)

#print axioms parameter

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
