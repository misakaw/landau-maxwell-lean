module
public import Sharp.Slide28Step
public import Sharp.Slide28Select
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

/-- A concrete finite difference. A strictly positive diffusivity
makes the excess uniform even when the transverse label is tiny. -/
def cost (t δ u : ℝ) := (1/(768*Axial.timeX t)+3/16)*u + δ/8

theorem exceptional.jump {v : Space 3} (hx : exceptional μ₀ t k v)
    (hn : Standard μ₀) (ht : 0 < t) (hb : t ≤ 1/2) :
    cost t (diffusivity μ₀ k) (r2 (Shift.off k v)) < change μ₀ t k v := by
  have hδ := hn.diffusivity_nonneg Early.h3 k
  have hh := budget_floor ht hδ
  have hr : 3/4*allowanceAt t k v + diffusivity μ₀ k < valueAt μ₀ t k v :=
    lt_of_le_of_lt (add_le_add le_rfl hh) hx
  apply lt_of_lt_of_le _ (change_lower hn ht hb k v)
  unfold allowanceAt factor at hr
  unfold cost
  have hp := Axial.timeX_pos ht
  field_simp at hr ⊢
  linarith only [hr]

theorem average_charge {ι : Type} [Fintype ι] {C : Cloud ι 3}
    (hn : Standard C.start) (ht : 0 < t) (k : Fin 3) :
    ∑ i, C.p i*charge t k (C.z i) = threshold t (diffusivity C.start k)/16 + diffusivity C.start k/4 := by
  unfold charge
  simp only [mul_left_comm (C.p _) (1/(384*Axial.timeX t)+1/4),← Finset.mul_sum]
  rw [Shift.cloud_side Early.h3 C hn k,Early.q3]
  have hx := Axial.timeX_pos ht
  unfold threshold limit
  field_simp
  ring

theorem step_ceiling {ι : Type} [Fintype ι] {C : Cloud ι 3}
    (hn : Standard C.start) (ht : 0 < t) (hb : t ≤ 1/2)
    (h : ∑ i, C.p i*change C.start t k (C.z i) ≤
      threshold t (diffusivity C.start k)/16 + diffusivity C.start k/4) :
    deriv (Shift.cloudEnergy C k t) 1 ≤ threshold t (diffusivity C.start k) := by
  apply average_step hn ht hb
  apply h.trans_eq
  have hx := Axial.timeX_pos ht
  unfold threshold limit
  field_simp
  ring

#print axioms exceptional.jump
#print axioms average_charge
#print axioms step_ceiling

end Prompt.Slide

end Dual

end
end Landau.Sharp
