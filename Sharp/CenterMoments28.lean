module
public import Sharp.CenterPoint28
public import Sharp.ChordWidths
public import Beams.Moments
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom

open LinearMoments Chord

theorem trace (hs : Standard μ) (hl : LinearLaw (prescribed μ) ν)
    (hz : ν 0 = Measure.dirac 0) (ht : 0 ≤ t) :
    (∑ k, diagonal (ν t) k) = (d:ℝ) * scale t := by
  let E : ℝ → ℝ := fun s => ∫ x, r2 x ∂ν s
  have hM : ∀ k u, 0 ≤ u → |prescribed μ u k| ≤ 2 :=
    fun k _ hu => prescribed_abs_le_two (ν := fun _ => μ) hs hl.dim k hu
  have hc : ContinuousOn E (Ici (0:ℝ)) :=
    moment_continuous HighMoments.r2_polynomialMoment hl hl.dim hM
  have hode : ∀ s, 0 < s → HasDerivAt E (2*((d:ℝ)-E s)) s := by
    intro s hs'
    have hd := moment_deriv HighMoments.r2_polynomialMoment hl hl.dim hM
      (rhs_r2_continuous hl hl.dim hM (prescribed_cont μ)) hs'
    have htrace := (hs.prescribed_allowed hl.dim hs'.le).trace
    have hdiag : E s = ∑ k, diagonal (ν s) k := (hl.second s hs'.le).total.value
    rw [rhs_r2 hl hl.dim hs'.le,htrace,← hdiag] at hd
    apply HasDerivAt.congr_deriv hd
    dsimp [E]
    ring
  have hsol := HighMoments.scalar_linear_ode_solution hc hode ht
  have hinit : E 0 = 0 := by simp [E,hz,r2]
  rw [hinit] at hsol
  rw [← (hl.second t ht).total.value]
  rw [show (∫ x, r2 x ∂ν t) = E t from rfl,hsol,scale]
  ring


theorem width_ode (hd : 2 ≤ d) (μ : Measure (Space d)) (j : Fin d) (s : ℝ) :
    HasDerivAt (fun r => meanWidth μ r j)
      (2*1-2*scale s + (2*thermalFactor d s-damp d*angularWidth d s)*offset μ j) s :=
  (scale_ode s).add ((angular_width_ode hd s).mul_const (offset μ j))

theorem second (hs : Standard μ) (hl : LinearLaw (prescribed μ) ν)
    (hz : ν 0 = Measure.dirac 0) (j : Fin d) (ht : 0 ≤ t) :
    diagonal (ν t) j = meanWidth μ t j := by
  let P : ℝ → ℝ := fun s => rawMoment (ν s) j j - meanWidth μ s j
  have hM : ∀ k u, 0 ≤ u → |prescribed μ u k| ≤ 2 :=
    fun k _ hu => prescribed_abs_le_two (ν := fun _ => μ) hs hl.dim k hu
  have hc : ContinuousOn P (Ici (0:ℝ)) :=
    (moment_continuous (Conservation.pairMoment_spec j j) hl hl.dim hM).sub
      (fun s _ => (width_ode hl.dim μ j s).continuousAt.continuousWithinAt)
  have hq : order d ≠ 0 := (order_pos hl.dim).ne'
  have hode : ∀ s, 0 < s → HasDerivAt P ((4+2/order d)*(0-P s)) s := by
    intro s hs'
    have hraw := moment_deriv (Conservation.pairMoment_spec j j) hl hl.dim hM
      (rhs_pairMoment_continuous hl hl.dim hM (prescribed_cont μ) j j) hs'
    apply HasDerivAt.congr_deriv (hraw.sub (width_ode hl.dim μ j s))
    rw [rhs_pairMoment hl hl.dim hs'.le,ite_eq_left rfl,ite_eq_left rfl,trace hs hl hz hs'.le]
    dsimp [P,driftRate,prescribed,meanWidth,damp,offset]
    unfold order at hq ⊢
    field_simp
    ring
  have hinit : P 0 = 0 := by simp [P,hz,rawMoment,meanWidth,scale,angularWidth_zero]
  have hsol := HighMoments.scalar_linear_ode_solution hc hode ht
  rw [hinit,sub_self,mul_zero,add_zero] at hsol
  exact sub_eq_zero.mp hsol

#print axioms second

end Center

end
end Landau.Sharp
