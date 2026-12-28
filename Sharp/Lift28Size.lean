module
public import Sharp.Slide28Cloud
public import Sharp.Slide28TailLarge
public import Sharp.Slide28Branch
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Lift

open Landau.Velocity.Atom

open Landau.Sharp.Dual Landau.Sharp.Dual.Prompt Landau.Sharp.Dual.Prompt.Slide

variable {ι : Type} [Fintype ι] {C : Cloud ι 3} {k : Fin 3} {δ x : ℝ}

theorem numerical (hx : 0 ≤ x) :
    2*Real.sqrt x ≤ Real.sqrt 3*(1/12+4*x) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [sq_nonneg (1-48*x)]

theorem first_budget {b : ℝ} (ht : 0 < t) (hd : 0 ≤ δ)
    (hh : Real.sqrt 3*b ≤ 2*δ) : b ≤ Real.sqrt (Axial.timeX t)*threshold t δ := by
  have hu : 0 < Real.sqrt 3 := by positivity
  have hp := Axial.timeX_pos ht
  have hx := Real.sqrt_pos.mpr hp
  apply (mul_le_mul_iff_right₀ hu).mp
  apply hh.trans
  have hf := mul_le_mul_of_nonneg_right (numerical hp.le) hd
  unfold threshold Slide.limit
  apply (mul_le_mul_iff_left₀ hx).mp
  refine le_trans (le_of_eq (by ring)) (hf.trans_eq ?_)
  let x := Axial.timeX t
  change Real.sqrt 3*(1/12+4*x)*δ = Real.sqrt 3*(Real.sqrt x*((1/12+4*x)*(δ/x)))*Real.sqrt x
  calc
    _ = Real.sqrt 3*(1/12+4*x)*((Real.sqrt x)^2*(δ/x)) := by
      rw [Real.sq_sqrt hp.le,mul_div_cancel₀ δ hp.ne']
    _ = _ := by ring

theorem first_label (hn : Standard C.start) (ht : 0 < t) (hb : t ≤ 1/2) (k : Fin 3)
    (v : Space 3) :
    Real.sqrt (Axial.timeX t)*valueAt C.start t k v ≤ Real.sqrt (r2 (Shift.off k v)) := by
  have hh : (valueAt C.start t k v)^2 ≤ r2 (Shift.off k v)/Axial.timeX t :=
    side_sq hn ht hb k v
  have hp := Axial.timeX_pos ht
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt hp.le,mul_comm]
  exact (le_div_iff₀ hp).mp hh

theorem first_cloud (hn : Standard C.start) (ht : 0 < t) (hb : t ≤ 1/2)
    (h : (∫ v, Real.sqrt (r2 (Shift.off k v)) ∂C.start) ≤
      Real.sqrt (Axial.timeX t)*threshold t (diffusivity C.start k)) :
    deriv (Shift.cloudEnergy C k t) 1 ≤ threshold t (diffusivity C.start k) := by
  have hp := Real.sqrt_pos.mpr (Axial.timeX_pos ht)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [branch_sum hn ht hb,Finset.mul_sum]
  rw [C.integral_start] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (first_label hn ht hb k (C.z i)) (C.positive i).le

#print axioms numerical
#print axioms first_budget
#print axioms first_cloud

end Lift

end
end Landau.Sharp
