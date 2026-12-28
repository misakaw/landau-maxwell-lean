module
public import Sharp.Slide28Move
public import Sharp.Slide28Heat
public import Sharp.Slide28TailSpeed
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

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk

def change (ρ : Measure (Space 3)) (t : ℝ) (k : Fin 3) (v : Space 3) :=
  Shift.dilation ρ k t v (9/8)-Shift.dilation ρ k t v 1

def charge (t : ℝ) (k : Fin 3) (v : Space 3) :=
  (1/(384*Axial.timeX t)+1/4)*r2 (Shift.off k v)

theorem change_lower (hn : Standard μ₀) (ht : 0 < t) (hb : t ≤ 1/2)
    (k : Fin 3) (v : Space 3) :
    (1/8)*valueAt μ₀ t k v - r2 (Shift.off k v)/(384*Axial.timeX t) ≤
      change μ₀ t k v := by
  obtain ⟨E,_,_,_⟩ := universal_realization Early.h3
  let z := Shift.off k v
  let u := Real.exp (-2*t) • z
  have hq := lower E hn ht hb k v u (1/8)
  rw [show (1:ℝ)+1/8 = 9/8 by norm_num] at hq
  have he : speedSq E.P (fun w => Shift.clockRayVelocity E μ₀ t (Shift.off k v) w-u) =
      Real.exp (-2*t)*scale t*r2 z := residual_speed_sq E μ₀ hn ht z
  rw [he,mul_div_assoc] at hq
  refine (sub_le_sub le_rfl ?_).trans hq
  have ha := mul_le_mul_of_nonneg_left (speed_allowance ht (r2_nonneg z))
    (sq_nonneg (1/8:ℝ))
  refine ha.trans_eq ?_
  have hx := Axial.timeX_pos ht
  change _ = r2 z / (384 * Axial.timeX t)
  field_simp
  ring

theorem slope_bound (hn : Standard μ₀) (ht : 0 < t) (hb : t ≤ 1/2)
    {v : Space 3} (hc : change μ₀ t k v ≤ charge t k v) :
    valueAt μ₀ t k v ≤ allowanceAt t k v := by
  have hh := (change_lower hn ht hb k v).trans hc
  unfold charge at hh
  unfold allowanceAt factor
  have hx := Axial.timeX_pos ht
  field_simp at hh ⊢
  linarith only [hh]

/-- One finite displacement for each label. Only their weighted mean
has to be bounded. -/
theorem average_step {ι : Type} [Fintype ι] {C : Cloud ι 3}
    (hn : Standard C.start) (ht : 0 < t) (hb : t ≤ 1/2)
    (h : ∑ i, C.p i*change C.start t k (C.z i) ≤
      (1/(192*Axial.timeX t)+1/2)*diffusivity C.start k) :
    deriv (Shift.cloudEnergy C k t) 1 ≤ threshold t (diffusivity C.start k) := by
  rw [branch_sum hn ht hb]
  have hx := Axial.timeX_pos ht
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (change_lower hn ht hb k (C.z i)) (C.positive i).le)
  have he := hh.trans h
  simp only [mul_sub,mul_left_comm (C.p _) ((1:ℝ)/8),← mul_div_assoc,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div] at he
  rw [Shift.cloud_side Early.h3 C hn k,Early.q3] at he
  unfold threshold limit
  field_simp at he ⊢
  linarith only [he]

#print axioms change_lower
#print axioms slope_bound
#print axioms average_step

end Prompt.Slide

end Dual

end
end Landau.Sharp
