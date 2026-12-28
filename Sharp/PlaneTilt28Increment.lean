module
public import Sharp.PlaneTilt28Step
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


open Landau.Dynamics Landau.Velocity.Atom
variable {η : Measure (Space 2)} {ε δ B : ℝ} {j : Fin 2} {v : Space 2}

/-- The finite comparison only involves two evaluations of a prescribed
kernel. Both have time t and least diffusivity δ, and differ in the label. -/
def gain (j : Fin 2) (t δ h : ℝ) (v : Space 2) :=
  pointEntropy j δ t v (1+h) - pointEntropy j δ t v 1

def price (j : Fin 2) (t : ℝ) (v : Space 2) :=
  1/6*(r2 (Shift.off j v)/scale t) + 9/200*scale t*(2+r2 v)

theorem least_price (ht : 0 < t) (hx : 5*ε/3 < scale t) (j : Fin 2) (v : Space 2) :
    3*ε/20 < price j t v := by
  have ha := (scale_range ht).1
  unfold price
  linarith only [hx,div_nonneg (r2_nonneg (Shift.off j v)) ha.le,
    mul_nonneg ha.le (r2_nonneg v)]

theorem Screen.increment (ha : Screen ε j t δ v) (hs : Standard η)
    (hj : δ = diffusivity η j) (hb : Shift.SmoothRays η j t B) (hB : 0 < B)
    (hh : 0 < h) (hm : B*h ≤ 1/100) :
    h * price j t v < PlaneTilt.gain j t δ h v := by
  have ht := ha.time
  have hx := (scale_range ht).1
  have hd := sector_of_window (y:=δ/scale t) ht
    (by rw [mul_div_cancel₀ _ hx.ne'];exact ha.region)
  have hg := (min_cost hd j v).trans_lt ha.gain
  have he := enlargement ht hb hB hh v
  rw [point_identity hs hj v t] at he
  rw [PlaneTilt.gain,mul_comm h]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ hh) he
  unfold price
  linarith only [hg,step_loss ht hm (r2_nonneg (Shift.off j v)),
    div_nonneg (r2_nonneg (Shift.off j v)) hx.le]

/-- A single interval of multiplicative steps works at every parameter. -/
def Steps (r : ℝ) : Prop := ∀ ε : ℝ, ∀ j : Fin 2, ∀ t δ : ℝ, ∀ v : Space 2,
  Screen ε j t δ v → ∀ η : Measure (Space 2), Standard η →
    δ = diffusivity η j → ∀ h ∈ Ioc 0 r, h * price j t v < PlaneTilt.gain j t δ h v

theorem uniform_steps : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Steps r := by
  obtain ⟨B,hB,hb⟩ := Shift.regular_all (d:=2) le_rfl
  refine ⟨min 1 (1/100/B),lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  intro ε j t δ v ha η hs hj h hh
  exact ha.increment hs hj (hb η hs j t ha.time ha.upper) hB hh.1
    ((mul_comm _ _).trans_le ((le_div_iff₀ hB).mp (hh.2.trans (min_le_right _ _))))

#print axioms uniform_steps

end PlaneTilt

end
end Landau.Sharp
