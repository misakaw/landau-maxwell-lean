module
public import Sharp.Slide28Branch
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
variable {ι : Type} [Fintype ι] {C : Cloud ι 3}

/-- A label whose local entropy derivative beats both a quadratic
allowance and an absolute term shared across the cloud. -/
def exceptional (ρ : Measure (Space 3)) (t : ℝ) (k : Fin 3) (v : Space 3) : Prop :=
  3/4*allowanceAt t k v + threshold t (diffusivity ρ k)/4 < valueAt ρ t k v

theorem select (hn : Standard C.start) (ht : 0 < t) (hb : t ≤ 1/2)
    (he : threshold t (diffusivity C.start k) < deriv (Shift.cloudEnergy C k t) 1) :
    ∃ i, exceptional C.start t k (C.z i) := by
  by_contra! hf
  rw [branch_sum hn ht hb] at he
  apply he.not_ge
  have hh : ∀ i, valueAt C.start t k (C.z i) ≤ 3/4*allowanceAt t k (C.z i) +
      threshold t (diffusivity C.start k)/4 := fun i => le_of_not_gt (hf i)
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hh i) (C.positive i).le).trans_eq
  simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (C.p _) ((3:ℝ)/4),
    ← Finset.mul_sum,← Finset.sum_mul,C.total,average hn ht]
  ring

theorem budget_floor (ht : 0 < t) (hd : 0 ≤ δ) :
    δ ≤ threshold t δ/4 := by
  have hu := linear_threshold ht hd
  have hv : 0 ≤ δ/(12*t) := by positivity
  linarith only [hu,hv]

theorem exceptional.wins {v : Space 3} (hx : exceptional μ₀ t k v)
    (ht : 0 < t) (hd : 0 ≤ diffusivity μ₀ k) :
    r2 (Shift.off k v)/(32*Axial.timeX t)+diffusivity μ₀ k < valueAt μ₀ t k v := by
  apply lt_of_le_of_lt _ hx
  apply add_le_add _ (budget_floor ht hd)
  have hp := Axial.timeX_pos ht
  unfold allowanceAt factor
  field_simp
  linarith only [mul_nonneg hp.le (r2_nonneg (Shift.off k v))]

#print axioms select
#print axioms exceptional.wins

end Prompt.Slide

end Dual

end
end Landau.Sharp
