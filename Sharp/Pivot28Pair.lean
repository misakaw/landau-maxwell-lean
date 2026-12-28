module
public import Sharp.Pivot28Energy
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

variable {σ l u v w : ℝ}

def scoreRoot (σ l : ℝ) := Real.sqrt (69/50*l*energy σ l)

theorem hot_velocity (hl : 0 ≤ l) (h : (2*v)^2 ≤ 69/100*(11/125*l)) :
    v ≤ Real.sqrt l/8 := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,hl,Real.sq_sqrt hl]

theorem hot_angle (hl : 0 ≤ l) (h : v^2 ≤ (3*69/100*l)*(17/10*l)) :
    v ≤ 2*l := by
  exact le_of_sq_le_sq (by linarith only [h,sq_nonneg l]) (by positivity)

theorem cold_velocity (hσ : 0 < σ) (hl : 0 ≤ l)
    (h : (2*v)^2 ≤ 44/25*(σ^2*l/2)) :
    v ≤ 47/100*σ*Real.sqrt l := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hl]
  linarith only [h,show 0 ≤ σ^2*l by positivity]

theorem cold_angle (hl : 0 ≤ l) (h : v^2 ≤ (2*l*(44/25))*(17/10*l)) :
    v ≤ 5/2*l := by
  exact le_of_sq_le_sq (by linarith only [h,sq_nonneg l]) (by positivity)

theorem hot_score (h : Window t σ l) (hu : u ∈ Icc 0 σ)
    (hv : v^2 ≤ 69/50*l*(meanCost t σ l u + matrixCost l u)) :
    v ≤ scoreRoot σ l := by
  exact Real.le_sqrt_of_sq_le (hv.trans
    (mul_le_mul_of_nonneg_left (h.cost_bound hu) (mul_nonneg (by norm_num) h.low)))

theorem restoring_score (h : Window t σ l) :
    (σ*l)^2/(6*(1-4*σ*l/3)^2) ≤ 7/40*(σ*l)^2 := by
  have hh := (h.pin (u:=σ) ⟨h.pos.le,le_rfl⟩).2
  have hp : 0 < 1-4*σ*l/3 := by linarith only [hh]
  rw [div_le_iff₀ (by positivity)]
  rw [mul_comm (7/40:ℝ),mul_assoc]
  exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [hh])

theorem restoring_pair (h : Window t σ l)
    (ha : v^2 ≤ 7/40*(σ*l)^2*(69/50*l))
    (hb : w^2 ≤ 7/40*(σ*l)^2*(9*σ*l)) :
    v+w ≤ σ*l*Real.sqrt l := by
  have hp := h.pos
  have hl := h.low
  have hh : 0 ≤ σ*l*Real.sqrt l := by positivity
  have he : (σ*l*Real.sqrt l)^2 = (σ*l)^2*l := by rw [mul_pow,Real.sq_sqrt hl]
  have hk := mul_le_mul_of_nonneg_right h.top (show 0 ≤ (σ*l)^2*l by positivity)
  have he' : (v+w)^2 ≤ (σ*l*Real.sqrt l)^2 := by
    rw [he]
    linarith only [ha,hb,hk,sq_nonneg (v-w),show 0 ≤ (σ*l)^2*l by positivity]
  exact le_of_sq_le_sq he' hh

#print axioms hot_velocity
#print axioms cold_velocity
#print axioms restoring_pair

end Prompt.Pivot

end Dual

end
end Landau.Sharp
