module
public import Sharp.Intrinsic29Heat
public import Sharp.Intrinsic29Units
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Intrinsic
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Arch (fraction time cutoff rewind gap clock_pos)
variable {G : ℕ → Grid T} {a : ℕ → ℝ} {h j θ : ℝ}
variable {l : ℝ}
/-- The normalized variance increments are computed from the two exact
terminally damped path weights at every step size. -/
theorem hot_deposit (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (ha : Valid ξ r h) (t : ℝ) :
    let u := instant d ξ r
    let v := instant d ξ (r+h)
    weight t u v -(1-l*ξ)*drift (beta d) t u v =
    Real.exp (-2*(t-v)) * hotUnit d l ξ v^2 * h * hotHeat d l ξ r h := by
  intro u v
  have hj := (Rectangle.small hd).1
  have hb := baseVar_pos hd hl ha.width
  rw [weight_eq,drift_eq (by positivity),hotUnit_sq hd hl ha.width]
  let H := lapse d ξ r h
  let e := Real.exp (-2*(t-v))
  calc
    _ = e*(2*H)*(exprel (-2*H)-(1-l*ξ)*kick (beta d) u H) := by
      change e*(2*H)*exprel (-2*H)-(1-l*ξ)*(e*(2*H)*kick (beta d) u H) = _
      ring
    _ = e*(h*width d ξ*pace d ξ r h)*(width d ξ*heatBase d l ξ r h) := by
      simp only [heatBase_eq hd ha,← lapse_eq_pace hd ha]
      rfl
    _ = _ := by
      change _ = e * ((Real.exp (4*v))⁻¹*baseVar d l ξ*width d ξ^2) * h *
        (Real.exp (4*v)*pace d ξ r h*heatBase d l ξ r h/baseVar d l ξ)
      field_simp

theorem cold_deposit (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (ha : Valid ξ r h) (t : ℝ) :
    let u := instant d ξ r
    let v := instant d ξ (r+h)
    weight t u v +beta d*(1-l*ξ)*drift (beta d) t u v =
    Real.exp (-2*(t-v)) * coldUnit d l ξ v^2 * h * coldHeat d l ξ r h := by
  intro u v
  have hj := (Rectangle.small hd).1
  have hb := baseVar_pos hd hl ha.width
  rw [weight_eq,drift_eq (by positivity),coldUnit_sq hd hl ha.width]
  let H := lapse d ξ r h
  let e := Real.exp (-2*(t-v))
  calc
    _ = e*(2*H)*(exprel (-2*H)+beta d*(1-l*ξ)*kick (beta d) u H) := by
      change e*(2*H)*exprel (-2*H)+beta d*(1-l*ξ)*(e*(2*H)*kick (beta d) u H) = _
      ring
    _ = e*(h*width d ξ*pace d ξ r h)*coldBase d l ξ r h := by
      simp only [coldBase,← lapse_eq_pace hd ha]
      rfl
    _ = _ := by
      change _ = e * ((Real.exp (2*(1+beta d)*v))⁻¹*baseVar d l ξ*width d ξ) * h *
        (Real.exp (2*(1+beta d)*v)*pace d ξ r h*coldBase d l ξ r h/baseVar d l ξ)
      field_simp

#print axioms hot_deposit
#print axioms cold_deposit

end Intrinsic
end
end Landau.Sharp
