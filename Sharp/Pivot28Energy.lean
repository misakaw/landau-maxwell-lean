module
public import Sharp.Pivot28Ratio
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

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

variable {σ l u : ℝ}

/-- Square of the parameter score after the diagonal correction. The
time and width in this expression are the fixed final values. -/
def energy (σ l : ℝ) := 6/5+11*l/10+7*l^2/10+9/10*(l/σ)

theorem energy_nonneg (hσ : 0 < σ) (hl : 0 ≤ l) : 0 ≤ energy σ l := by
  unfold energy
  positivity

def meanCost (t σ l u : ℝ) :=
  (17/40+59*l/100+5/3*l*t/σ^2)/(1-u*l)

def matrixCost (l u : ℝ) :=
  7/10+3/10*(l/(1-u*l))+63/100*(l/(1-u*l))^2

namespace Window

theorem angle_time (h : Window t σ l) :
    5/3*l*t/σ^2 ≤ 7/8*(l/σ) := by
  have hp := h.pos
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h.ratio h.low]

theorem mean_bound (h : Window t σ l) (hu : u ∈ Icc 0 σ) :
    meanCost t σ l u ≤ (17/40+59*l/100+7/8*(l/σ))*(101/100) := by
  have hp := h.pos
  have hl := h.low
  have hr := (h.pin hu).1
  have hp' : 0 < 1-u*l := by linarith only [hr]
  have hi : 1 ≤ 101/100*(1-u*l) := by linarith only [hr]
  rw [meanCost,div_le_iff₀ hp',mul_assoc _ (101/100:ℝ) (1-u*l)]
  refine (add_le_add (le_refl _) h.angle_time).trans ?_
  exact le_mul_of_one_le_right (by positivity) hi

theorem matrix_bound (h : Window t σ l) (hu : u ∈ Icc 0 σ) :
    matrixCost l u ≤ 7/10+3/10*(l*(101/100))+63/100*(l*(101/100))^2 := by
  have hl := h.low
  have hr := (h.pin hu).1
  have hp : 0 < 1-u*l := by linarith only [hr]
  have hh : l/(1-u*l) ≤ l*(101/100) := by
    rw [div_le_iff₀ hp,mul_assoc]
    exact le_mul_of_one_le_right hl (by linarith only [hr])
  unfold matrixCost
  gcongr

theorem cost_bound (h : Window t σ l) (hu : u ∈ Icc 0 σ) :
    meanCost t σ l u + matrixCost l u ≤ energy σ l := by
  have hh := add_le_add (h.mean_bound hu) (h.matrix_bound hu)
  unfold energy
  linarith only [hh,h.low,sq_nonneg l,div_nonneg h.low h.pos.le]

theorem inverse_bounds (h : Window t σ l) (hu : u ∈ Icc 0 σ) :
    2/((1-4*u*l/3)*(3-u)) ≤ 69/100 ∧
    7/4/(1-u*l) ≤ 44/25 ∧
    (9/2)/(1-4*u*l/3)^2 ≤ 14/3 ∧
    5/3/(1-u*l) ≤ 17/10 := by
  have hr := (h.pin hu).2
  have hk := (h.pin hu).1
  have hh := hu.2.trans h.top
  have hp : 0 < 1-4*u*l/3 := by linarith only [hr]
  have hb : 0 < 3-u := by linarith only [hh]
  refine ⟨(div_le_iff₀ (mul_pos hp hb)).mpr ?_,(div_le_iff₀ (by linarith only [hk])).mpr ?_,
    (div_le_iff₀ (pow_pos hp 2)).mpr ?_,(div_le_iff₀ (by linarith only [hk])).mpr ?_⟩
  · have hx : 2949/1000 ≤ 3-u := by linarith only [hh]
    linarith only [mul_le_mul hr hx (by norm_num) hp.le]
  · linarith only [hk]
  · nlinarith only [hr]
  · linarith only [hk]

end Window

#print axioms Window.cost_bound
#print axioms Window.inverse_bounds

end Prompt.Pivot

end Dual

end
end Landau.Sharp
