module
public import Sharp.Half28Label
public import Sharp.Half28Match
public import Sharp.Slide28Step
public import Sharp.Slide28TailSpeed
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Half

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ}

open Landau.Sharp.Dual Landau.Sharp.Dual.Prompt Landau.Sharp.Dual.Prompt.Slide
variable {μ₀ : Measure (Space 3)} {ι : Type} [Fintype ι] {C : Cloud ι 3} {k : Fin 3}

/-- The shift by the expected velocity and the independent noise
subtraction can be performed together, before bounding the norm. -/
theorem side (hn : Standard μ₀) (ht : 0 < t) (hb : t ≤ 1/2)
    (k : Fin 3) (v : Space 3) :
    (2*valueAt μ₀ t k v)^2 ≤ r2 (Shift.off k v)/Axial.timeX t := by
  obtain ⟨E,_,_,_⟩ := universal_realization Early.h3
  let z := Shift.off k v
  let u := Real.exp (-2*t) • z
  have h := label E Early.h3 hn ht (v k • e k) z u 1
    (Shift.dilation_diff Early.h3 hn ht hb k v zero_le_one)
  change (2*valueAt μ₀ t k v)^2 ≤ ((3:ℕ):ℝ)*(bandClock 3 0 t)⁻¹*
    speedSq E.P (V E μ₀ t z u) at h
  have hm : speedSq E.P (fun p => Shift.clockRayVelocity E μ₀ t z p-u) =
      Real.exp (-2*t)*scale t*r2 z := residual_speed_sq E μ₀ hn ht z
  rw [speed E Early.h3 hn ht,hm] at h
  refine h.trans ?_
  have hβ : 0 < bandClock 3 0 t :=
    bandClock_pos_of_pos Early.h3 le_rfl zero_le_one ht
  have hx := Axial.timeX_pos ht
  have hh := speed_allowance ht (r2_nonneg z)
  change _ ≤ r2 z/Axial.timeX t
  norm_num only [Nat.cast_ofNat]
  field_simp at hh ⊢
  linarith only [hh]

theorem first_label (hn : Standard C.start) (ht : 0 < t) (hb : t ≤ 1/2) (k : Fin 3)
    (v : Space 3) :
    Real.sqrt (Axial.timeX t)*(2*valueAt C.start t k v) ≤ Real.sqrt (r2 (Shift.off k v)) := by
  have hh : (2*valueAt C.start t k v)^2 ≤ r2 (Shift.off k v)/Axial.timeX t :=
    side hn ht hb k v
  have hp := Axial.timeX_pos ht
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt hp.le,mul_comm]
  exact (le_div_iff₀ hp).mp hh

theorem first_cloud (hn : Standard C.start) (ht : 0 < t) (hb : t ≤ 1/2)
    (h : (∫ v, Real.sqrt (r2 (Shift.off k v)) ∂C.start) ≤
      2*Real.sqrt (Axial.timeX t)*threshold t (diffusivity C.start k)) :
    deriv (Shift.cloudEnergy C k t) 1 ≤ threshold t (diffusivity C.start k) := by
  have hp := Real.sqrt_pos.mpr (Axial.timeX_pos ht)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*Real.sqrt (Axial.timeX t) by positivity)).mp
  rw [branch_sum hn ht hb,Finset.mul_sum]
  rw [C.integral_start] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i _
  rw [mul_left_comm,mul_comm (2:ℝ),mul_assoc _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (first_label hn ht hb k (C.z i)) (C.positive i).le

#print axioms side
#print axioms first_cloud

end Half

end
end Landau.Sharp
