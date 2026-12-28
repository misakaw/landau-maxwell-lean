module
public import Sharp.PlaneMix28Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneMix

open Landau.Dynamics Landau.Velocity.Atom PlaneAxis

variable {ρ : Measure (Space 2)} {ξ : Curve 2} {z : ℝ} {j i : Fin 2}


theorem thermal_pos (ht : 0 < t) :
    0 < variance 0 t ∧ 0 < variance 2 t ∧ 0 < lower 0 t ∧ 0 < lower 2 t := by
  have h₀ := clockVar_pos le_rfl axis_standard ht 0
  have h₂ := clockVar_pos le_rfl axis_standard ht 1
  rw [variance_eq,axis_hot] at h₀
  rw [variance_eq,axis_cold] at h₂
  have h₁ := bandClock_pos_of_pos (d:=2) le_rfl (show (0:ℝ) ≤ 0 from le_rfl) zero_le_one ht
  rw [lower_eq] at h₁
  refine ⟨h₀,h₂,h₁,?_⟩
  have hh : 0 < u t := Real.exp_pos _
  have he : R t = (u t)^4 := by
    rw [← thermal_two,Blur.Plane.thermal (u:=u t) rfl]
  have hu : u t < 1 := by rw [u,Real.exp_lt_one_iff];linarith
  have hB : 0 < B t := by
    rw [B,he]
    have hw := pow_lt_one₀ hh.le hu (show (3:ℕ) ≠ 0 by decide)
    nlinarith only [mul_lt_mul_of_pos_left hw hh]
  have hs : 0 < PlaneAxis.s t := (scale_range ht).1
  rw [lower]
  linarith

variable {α : Type*} [TopologicalSpace α] {a₀ : α} {X Y : α → ℝ}

theorem charge_cont (hx : ContinuousAt X a₀) (hy : ContinuousAt Y a₀)
    (ht : 0 < Y a₀) (he : X a₀ = 0 ∨ X a₀ = 2) :
    ContinuousAt (fun a => charge (X a) (Y a)) a₀ := by
  obtain ⟨h₀,h₂,h₁,h₃⟩ := thermal_pos ht
  have hv : 0 < variance (X a₀) (Y a₀) := by rcases he with h | h <;> rw [h] <;> assumption
  have hl : 0 < lower (X a₀) (Y a₀) * lower (2-X a₀) (Y a₀) := by
    rcases he with h | h
    · rw [h,sub_zero];exact mul_pos h₁ h₃
    rw [h,sub_self];exact mul_pos h₃ h₁
  have hc (X : α → ℝ) (hx : ContinuousAt X a₀) (hv : 0 < variance (X a₀) (Y a₀)) :
      ContinuousAt (fun a => projection (X a) (Y a)) a₀ := by
    unfold projection
    exact ContinuousAt.div (by unfold halfRate blend u R; fun_prop)
      (by unfold variance blend C E u R; fun_prop) hv.ne'
  have hI : ContinuousAt (fun a => information (X a) (Y a)) a₀ := by
    unfold information
    exact ContinuousAt.div (by unfold PlaneAxis.s M u R;fun_prop)
      (by unfold lower PlaneAxis.s B u R;fun_prop) hl.ne'
  have hE : ContinuousAt (fun a => excess (X a) (Y a)) a₀ := by
    exact hI.sub (ContinuousAt.div continuousAt_const
      (by unfold variance blend C E u R;fun_prop) hv.ne')
  have hP := hc X hx hv
  have hP₀ := hc (fun _ => 0) continuousAt_const h₀
  have hP₂ := hc (fun _ => 2) continuousAt_const h₂
  apply hP.add (hE.sqrt.mul (ContinuousAt.sqrt ?_))
  unfold residual hotCost coldCost blend hotCap coldCap
  have hv₀ : ContinuousAt (fun a => variance 0 (Y a)) a₀ := by
    simp only [variance_hot];unfold C R u;fun_prop
  have hv₂ : ContinuousAt (fun a => variance 2 (Y a)) a₀ := by
    simp only [variance_cold];unfold E R;fun_prop
  fun_prop

#print axioms charge_cont

end PlaneMix

end
end Landau.Sharp
